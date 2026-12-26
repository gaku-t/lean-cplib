import Cplib.Idiom.Core.Input
import Cplib.DataStructure.UnionFind.Basic
/-!
AtCoder Library Practice Contest A - Disjoint Set Union
https://atcoder.jp/contests/practice2/tasks/practice2_a

提出用の1ファイルは `scripts/bundle verify/Practice2A.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let q ← sc.nat
  let mut uf := UnionFind.create n
  let mut out := ""
  for _ in [0:q] do
    let t ← sc.nat
    let u ← sc.nat
    let v ← sc.nat
    if t == 0 then
      uf := uf.merge u v
    else
      out := out ++ (if uf.same u v then "1\n" else "0\n")
  IO.print out
