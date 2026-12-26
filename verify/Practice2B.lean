import Cplib.Idiom.Core.Input
import Cplib.DataStructure.FenwickTree.Basic
/-!
AtCoder Library Practice Contest B - Fenwick Tree
https://atcoder.jp/contests/practice2/tasks/practice2_b

提出用の1ファイルは `scripts/bundle verify/Practice2B.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let q ← sc.nat
  let a ← sc.nats n
  let mut ft := FenwickTree.ofArray a
  let mut out := ""
  for _ in [0:q] do
    let t ← sc.nat
    let x ← sc.nat
    let y ← sc.nat
    if t == 0 then
      ft := ft.add x y
    else
      out := out ++ toString (ft.sum x y) ++ "\n"
  IO.print out
