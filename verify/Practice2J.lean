import Cplib.Idiom.Core.Input
import Cplib.DataStructure.SegTree.Basic
/-!
AtCoder Library Practice Contest J - Segment Tree
https://atcoder.jp/contests/practice2/tasks/practice2_j

提出用の1ファイルは `scripts/bundle verify/Practice2J.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let q ← sc.nat
  let a ← sc.nats n
  let mut st := SegTree.ofArray max 0 a
  let mut out := ""
  for _ in [0:q] do
    let t ← sc.nat
    let x ← sc.nat
    let y ← sc.nat
    if t == 1 then
      st := st.set (x - 1) y
    else if t == 2 then
      out := out ++ toString (st.prod (x - 1) y) ++ "\n"
    else
      -- 最大値が y 未満のまま伸ばせる右端の次（1 始まり）
      out := out ++ toString (st.maxRight (x - 1) (· < y) + 1) ++ "\n"
  IO.print out
