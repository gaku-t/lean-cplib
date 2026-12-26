import Cplib.Idiom.Core.Input
import Cplib.Idiom.Core.Output
import Cplib.Math.Factor.Basic
/-!
ABC180 C - Cream puff
https://atcoder.jp/contests/abc180/tasks/abc180_c

約数を小さい順に出力する。

提出用の1ファイルは `scripts/bundle verify/ABC180C.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  printLines (divisors n)
