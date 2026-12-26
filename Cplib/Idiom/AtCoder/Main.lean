import Cplib.Idiom.Core.Input
import Cplib.Idiom.Core.Output
-- @snippet main: AtCoder用の main の雛形（入出力つき）
/-!
AtCoder の提出ファイルの骨組み。提出ファイルの先頭には `import Batteries`
を置く前提（ジャッジには mathlib 経由で Batteries が入っている）。
-/
open Cplib

def solve (sc : Scanner) : IO Unit := do
  let n ← sc.nat
  -- @cursor
  IO.println n

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  solve sc
