import Cplib.Idiom.Core.Input
import Cplib.Idiom.Core.Output
-- @snippet main: AtCoder用の main の雛形（入出力つき）
/-!
AtCoder の提出ファイルの骨組み。提出ファイルの先頭には `import Std`
を置く前提（Std は Lean に付属。Batteries より起動が速く、メモリも少ない）。
-/
open Cplib

def solve (sc : Scanner) : IO Unit := do
  let n ← sc.nat
  -- @cursor
  IO.println n

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  solve sc
