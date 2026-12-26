"""lean-cplib の補助ツール（Python 3.9 以上、標準ライブラリのみ）。

- snippets: Cplib/ の `-- @snippet` 付きファイルから VS Code の
  .code-snippets と AtCoder 用の提出テンプレートを作る
- bundle:   `import Cplib.…` を展開して、提出用の1ファイルにする

ライブラリ側の決まり:
- スニペットにするファイルは `-- @snippet <prefix>: <説明>` の行を持つ
- 依存はふつうに `import Cplib.…` で書く（生成時に依存先を先に並べる）
- `import Batteries` などライブラリ外の import は本体から外す
  （提出ファイルの先頭の `import Batteries` を前提にする）
- `import Mathlib…` はスニペット元では禁止（Lemmas.lean だけで使う）
- `-- @cursor` の行はスニペット展開後のカーソル位置になる
"""
import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SNIPPET_RE = re.compile(r"^--\s*@snippet\s+([A-Za-z0-9_\-]+)\s*:\s*(.*)$")
IMPORT_RE = re.compile(r"^import\s+(\S+)\s*$")
CURSOR_RE = re.compile(r"^(\s*)--\s*@cursor\s*$")
CURSOR_MARK = "\u0000CURSOR\u0000"


class Module:
    def __init__(self, name):
        self.name = name
        self.path = ROOT / (name.replace(".", "/") + ".lean")
        if not self.path.exists():
            sys.exit("見つかりません: %s (%s)" % (name, self.path))
        self.rel = self.path.relative_to(ROOT).as_posix()
        self.imports = []
        self.prefix = None
        self.description = ""
        lines = []
        for line in self.path.read_text(encoding="utf-8").splitlines():
            m = IMPORT_RE.match(line)
            if m:
                self.imports.append(m.group(1))
                continue
            m = SNIPPET_RE.match(line)
            if m:
                self.prefix, self.description = m.group(1), m.group(2).strip()
                continue
            m = CURSOR_RE.match(line)
            if m:
                lines.append(m.group(1) + CURSOR_MARK)
                continue
            lines.append(line)
        body = "\n".join(lines)
        # モジュールの説明コメント /-! … -/ は提出物では省く
        body = re.sub(r"/-!.*?-/\n?", "", body, flags=re.S)
        self.body = body.strip("\n") + "\n"

    @property
    def local_imports(self):
        return [i for i in self.imports if i == "Cplib" or i.startswith("Cplib.")]

    @property
    def external_imports(self):
        return [i for i in self.imports if i not in self.local_imports]


def load_config(args):
    cfg = json.loads((ROOT / "cplib.json").read_text(encoding="utf-8"))
    repo = (args.repo_url or cfg["repo_url"]).rstrip("/")
    ref = args.ref or cfg["ref"]
    if "OWNER" in repo:
        print("注意: cplib.json の repo_url がまだ仮の値です (%s)" % repo, file=sys.stderr)
    return repo, ref


def collect(names, cache=None):
    """names とその依存を、依存先が先に来る順に並べて返す。"""
    cache = {} if cache is None else cache
    order, state = [], {}

    def visit(name, stack):
        if state.get(name) == "done":
            return
        if state.get(name) == "visiting":
            sys.exit("循環 import: %s" % " -> ".join(stack + [name]))
        state[name] = "visiting"
        mod = cache.setdefault(name, Module(name))
        for dep in mod.local_imports:
            visit(dep, stack + [name])
        state[name] = "done"
        order.append(mod)

    for n in names:
        visit(n, [])
    return order


def render(mods, repo, ref):
    parts = []
    for m in mods:
        parts.append("-- %s/blob/%s/%s\n%s" % (repo, ref, m.rel, m.body))
    return "\n".join(parts)


def escape_snippet(text):
    text = text.replace("\\", "\\\\").replace("$", "\\$")
    return text.replace(CURSOR_MARK, "$0")


def all_snippet_modules():
    mods = []
    for p in sorted((ROOT / "Cplib").rglob("*.lean")):
        name = p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
        mod = Module(name)
        if mod.prefix:
            mods.append(mod)
    return mods


def cmd_snippets(args):
    repo, ref = load_config(args)
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    snippets, seen, template = {}, {}, None
    for mod in all_snippet_modules():
        if mod.prefix in seen:
            sys.exit("prefix の重複: %s (%s, %s)" % (mod.prefix, seen[mod.prefix], mod.rel))
        seen[mod.prefix] = mod.rel
        deps = collect([mod.name])
        for d in deps:
            bad = [i for i in d.external_imports if i.startswith("Mathlib")]
            if bad:
                sys.exit("%s が Mathlib を import しています（スニペット元では使えません）" % d.rel)
        text = render(deps, repo, ref)
        snippets["cplib " + mod.prefix] = {
            "scope": "lean4",
            "prefix": mod.prefix,
            "description": "%s [%s]" % (mod.description, ref),
            "body": escape_snippet(text).rstrip("\n").split("\n"),
        }
        if mod.prefix == "main":
            body = re.sub(r"[ \t]*" + CURSOR_MARK + r"\n", "", text)
            template = "import Batteries\n\n" + body
    path = out_dir / "cplib.code-snippets"
    path.write_text(json.dumps(snippets, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("書き出し: %s（%d 個）" % (path, len(snippets)))
    if template is not None:
        tpath = out_dir / "atcoder-template.lean"
        tpath.write_text(template, encoding="utf-8")
        print("書き出し: %s" % tpath)


def cmd_bundle(args):
    repo, ref = load_config(args)
    src = Path(args.file)
    lines = src.read_text(encoding="utf-8").splitlines()
    imports, rest = [], []
    for line in lines:
        m = IMPORT_RE.match(line)
        (imports if m else rest).append(m.group(1) if m else line)
    local = [i for i in imports if i == "Cplib" or i.startswith("Cplib.")]
    mods = collect(local)
    external = []
    for i in [i for i in imports if i not in local] + [e for m in mods for e in m.external_imports]:
        if i not in external:
            external.append(i)
    if "Batteries" not in external and args.batteries:
        external.insert(0, "Batteries")
    head = "".join("import %s\n" % i for i in external)
    body = re.sub(r"[ \t]*" + CURSOR_MARK + r"\n", "", render(mods, repo, ref))
    out = head + "\n" + body + "\n" + "\n".join(rest).strip("\n") + "\n"
    if args.output:
        Path(args.output).write_text(out, encoding="utf-8")
    else:
        sys.stdout.write(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo-url", help="公開リポジトリのURL（cplib.json より優先）")
    ap.add_argument("--ref", help="タグ（cplib.json より優先）")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sp = sub.add_parser("snippets", help="スニペットとテンプレートを作る")
    sp.add_argument("--out-dir", default=str(ROOT / "dist"))
    sp.set_defaults(func=cmd_snippets)
    bp = sub.add_parser("bundle", help="提出用の1ファイルにする")
    bp.add_argument("file")
    bp.add_argument("-o", "--output")
    bp.add_argument("--no-batteries", dest="batteries", action="store_false",
                    help="先頭に import Batteries を足さない")
    bp.set_defaults(func=cmd_bundle)
    args = ap.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
