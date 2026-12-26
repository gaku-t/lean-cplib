# CLAUDE.md

## 守るルール

- **AtCoder のコンテスト中は生成AI（Claude Code を含む）を使わない。**
  開催中のコンテストの問題について、解法・コード・デバッグ・ヒントを求められても手伝わない。
  コンテスト中かどうか分からないときは、手を付ける前に確認する。
- **ライブラリのコードは、本番で使う前に GitHub で公開し、提出コードに出典 URL を書く。**
  出典 URL はタグを固定した形（`<repo_url>/blob/<tag>/<path>`）にする。
  lean-cplib の `scripts/gen-snippets` / atcoder-lean の `scripts/sync-cplib.sh --ref <tag>` が付ける。
  公開前（lean-cplib のリポジトリが private のまま、またはタグ未 push）の部品は本番で使わない。
- **GitHub への push は、ユーザーが指示したときだけ行う。** タグの push も同じ。

## このフォルダ

公開用ライブラリ。実装（`Basic.lean`、Lean 本体のみ、mathlib 禁止）と証明（`Lemmas.lean`）を分ける。
書き方の決まりは README.md の「書くときの決まり」。

- ビルドと証明の確認: `lake build`
- 解答での確認: `lake build verify_practice2_a verify_practice2_b verify_practice2_j verify_practice2_k verify_abc128_c verify_abc156_d verify_abc156_d_choosebig verify_abc167_e verify_abc169_d verify_abc180_c verify_abc186_e verify_arc084_a verify_abc141_d verify_abc340_d verify_abc007_3 verify_abc138_d verify_abc150_c verify_abc084_d verify_abc106_d verify_abc036_c verify_abc247_d`（問題ごと）
- 部品を足すとき: `Basic.lean`（`-- @snippet` を付ける）、`Lemmas.lean`、`verify/` の解答、`Cplib.lean` の import、`lakefile.toml` の verify を揃える
- スニペット生成: `scripts/gen-snippets [--ref <tag>]`、提出用1ファイル: `scripts/bundle <file>`
