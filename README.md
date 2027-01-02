# lean-cplib

AtCoder（Lean v4.22.0）向けの競技プログラミング用ライブラリ。
「実装（提出に貼る部分）」と「証明（提出には使わない部分）」を分けて育て、
VS Code のスニペットと提出用テンプレートは実装から自動で生成する。

## 構成

```
lean-cplib/
├─ lean-toolchain            ← leanprover/lean4:v4.22.0（AtCoder のジャッジと同じ）
├─ lakefile.toml             ← mathlib v4.22.0（証明用）、verify の実行ファイル
├─ cplib.json                ← 公開リポジトリの URL とタグ（スニペットの出典 URL に使う）
├─ Cplib.lean                ← 全部を import するまとめ
├─ Cplib/
│  ├─ DataStructure/FenwickTree/
│  │  ├─ Basic.lean          ← 実装（Lean本体のみ）。スニペット `fenwick`
│  │  └─ Lemmas.lean         ← 性質の証明
│  ├─ DataStructure/UnionFind/
│  │  ├─ Basic.lean          ← 実装（Lean本体のみ）。スニペット `unionfind`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ DataStructure/SegTree/
│  │  ├─ Basic.lean          ← セグメント木（二分探索つき）。スニペット `segtree`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ DataStructure/LazySegTree/
│  │  ├─ Basic.lean          ← 遅延セグメント木。スニペット `lazysegtree`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ DataStructure/Heap/
│  │  ├─ Basic.lean          ← 優先度付きキュー。スニペット `heap`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ DataStructure/Deque/
│  │  ├─ Basic.lean          ← 両端キュー。スニペット `deque`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Graph/Search/
│  │  ├─ Basic.lean          ← 隣接リスト・BFS・DFS。スニペット `graph`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Graph/Dijkstra/
│  │  ├─ Basic.lean          ← ダイクストラ法（heap を使う）。スニペット `dijkstra`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Algorithm/Bisect/
│  │  ├─ Basic.lean          ← 二分探索。スニペット `bisect`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Algorithm/Compress/
│  │  ├─ Basic.lean          ← 座標圧縮・整列（bisect を使う）。スニペット `compress`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Algorithm/PrefixSum/
│  │  ├─ Basic.lean          ← 累積和（1次元・2次元）。スニペット `cumsum`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Algorithm/Permutations/
│  │  ├─ Basic.lean          ← 順列の列挙・次の順列。スニペット `permutations`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Algorithm/Subsets/
│  │  ├─ Basic.lean          ← 部分集合・組み合わせの列挙。スニペット `subsets`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Math/Factor/
│  │  ├─ Basic.lean          ← 素因数分解・約数列挙。スニペット `factor`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Math/Sieve/
│  │  ├─ Basic.lean          ← 素数の篩。スニペット `sieve`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Math/ExtGcd/
│  │  ├─ Basic.lean          ← 拡張ユークリッド・mod の逆元。スニペット `extgcd`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Math/ModInt/
│  │  ├─ Basic.lean          ← 実装（Lean本体のみ）。スニペット `modint`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Math/Combination/
│  │  ├─ Basic.lean          ← nCr などの表（modint を使う）。スニペット `comb`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  ├─ Math/ChooseBig/
│  │  ├─ Basic.lean          ← n が大きいときの nCk（modint を使う）。スニペット `choosebig`
│  │  └─ Lemmas.lean         ← 性質の証明と計算例
│  └─ Idiom/
│     ├─ Core/Input.lean     ← 入力スキャナ（Lean本体のみ）。スニペット `input`
│     ├─ Core/Output.lean    ← 出力の定型（Lean本体のみ）。スニペット `output`
│     └─ AtCoder/Main.lean   ← AtCoder 用の main の雛形。スニペット `main`、テンプレートの元
├─ verify/Practice2A.lean    ← AtCoder Library Practice Contest A（Disjoint Set Union）の解答
├─ verify/Practice2B.lean    ← AtCoder Library Practice Contest B（Fenwick Tree）の解答
├─ verify/ABC156D.lean       ← ABC156 D（Bouquet）の解答（modint）
├─ verify/ABC156DChooseBig.lean ← 同じ問題の、`choosebig` を使う版
├─ verify/ABC167E.lean       ← ABC167 E（Colorful Blocks）の解答（nCr）
├─ verify/Practice2J.lean    ← AtCoder Library Practice Contest J（Segment Tree）の解答
├─ verify/Practice2K.lean    ← AtCoder Library Practice Contest K（Range Affine Range Sum）の解答
├─ verify/ABC128C.lean       ← ABC128 C（Switches）の解答（部分集合の列挙）
├─ verify/ABC169D.lean       ← ABC169 D（Div Game）の解答（素因数分解）
├─ verify/ABC180C.lean       ← ABC180 C（Cream puff）の解答（約数列挙）
├─ verify/ABC186E.lean       ← ABC186 E（Throne）の解答（拡張ユークリッド）
├─ verify/ARC084A.lean       ← ABC077 C / ARC084 A（Snuke Festival）の解答（二分探索）
├─ verify/ABC141D.lean       ← ABC141 D（Powerful Discount Tickets）の解答（優先度付きキュー）
├─ verify/ABC247D.lean       ← ABC247 D（Cylinder）の解答（両端キュー）
├─ verify/ABC340D.lean       ← ABC340 D（Super Takahashi Bros.）の解答（ダイクストラ法）
├─ verify/ABC007C.lean       ← ABC007 C（幅優先探索）の解答（BFS）
├─ verify/ABC138D.lean       ← ABC138 D（Ki）の解答（DFS）
├─ verify/ABC150C.lean       ← ABC150 C（Count Order）の解答（順列）
├─ verify/ABC084D.lean       ← ABC084 D（2017-like Number）の解答（篩・累積和）
├─ verify/ABC106D.lean       ← ABC106 D（AtCoder Express 2）の解答（2次元の累積和）
├─ verify/ABC036C.lean       ← ABC036 C（座圧）の解答（座標圧縮）
├─ scripts/
│  ├─ gen-snippets           ← dist/cplib.code-snippets と dist/atcoder-template.lean を作る
│  ├─ bundle                 ← import Cplib.… を展開して提出用の1ファイルにする
│  └─ cplib_tool.py          ← 上の2つの本体（Python 3.9 以上、標準ライブラリのみ）
└─ dist/                     ← 生成物の置き場（git には入れない）
```

## 書くときの決まり

- **Basic.lean（実装）:** mathlib を import しない。依存は `import Cplib.…` で書く。
  生成時に import 行は外され、依存先が先に並ぶ。
  `Idiom/Core` と、なるべく `DataStructure` も Lean 本体だけで書く
  （Batteries のないジャッジでも貼れるように）。提出ファイルの先頭は `import Std`。
- **スニペットにする印:** ファイルのどこかに `-- @snippet <prefix>: <説明>` の行を置く。
  `-- @cursor` の行は、スニペット展開後のカーソル位置になる。
- **モジュールの説明 `/-! … -/`** は生成時に省かれる（提出物を短くするため）。`/-- … -/` は残る。
- **Lemmas.lean（証明）:** mathlib を import してよい。スニペットにはならない。

## スニペットとテンプレートの生成

```sh
chmod +x scripts/gen-snippets scripts/bundle   # 1回だけ
scripts/gen-snippets                           # dist/ に出力
scripts/gen-snippets --ref v0.3.0 --out-dir ../atcoder-lean/.vscode
```

- 各スニペットは、依存先も含めた部品ごとに先頭へ
  `-- <repo_url>/blob/<ref>/<ファイルのパス>` のコメントが付く。
- 依存先が重なる2つの部品（例: `comb` と `choosebig` はどちらも modint を含む）を両方貼ると
  「already been declared」のエラーになる。そのときは2つ目の重なった部品
  （`-- https://…` の行から次の `-- https://…` の手前まで）を消す。
- `cplib.json` の `repo_url` は公開リポジトリ、`ref` は出典 URL に使うタグ。
- コンテスト用フォルダへの取り込みは、atcoder-lean 側の `scripts/sync-cplib.sh` が便利。

## 公開の流れ（案）

1. 部品を足して `lake build` と verify が通ることを確かめる
2. タグを付けて GitHub に push する（例: v0.3.0）
3. `scripts/gen-snippets --ref v0.3.0` でスニペットを作り直す
   （タグを固定した URL にしておくと、提出コードと公開版が必ず一致する）

## 動作確認（verify）

解答は [AtCoder Library Practice Contest](https://atcoder.jp/contests/practice2) の問題ごとに置く
（`verify_practice2_a` は Union-Find、`verify_practice2_b` は Fenwick 木、
`verify_practice2_j` はセグメント木、`verify_practice2_k` は遅延セグメント木）。
練習コンテストにない部品は、過去問で確かめる（`verify_abc156_d` は modint、[ABC156 D](https://atcoder.jp/contests/abc156/tasks/abc156_d)。
`verify_abc156_d_choosebig` は n が大きいときの nCk、
`verify_abc167_e` は nCr、[ABC167 E](https://atcoder.jp/contests/abc167/tasks/abc167_e)）。

```sh
lake build verify_practice2_b
.lake/build/bin/verify_practice2_b < input.txt
scripts/bundle verify/Practice2B.lean -o /tmp/submit.lean   # 提出用の1ファイル
```

`/tmp/submit.lean` を AtCoder Library Practice Contest の B 問題に提出すれば、ジャッジで確かめられる。

## メモ

- `lake update` のあと、mathlib のビルド済みキャッシュも自動で取りに行く。
  いまの Lemmas.lean は mathlib を使っていないので、キャッシュがなくてもビルドできる。
- このライブラリの Batteries は mathlib v4.22.0 が固定する版、コンテスト用フォルダ（ジャッジと同じ構成）の
  Batteries は lean-regex 経由で決まる別の版になる。Basic.lean を Lean 本体だけで書いているのはこのため。
