import Cplib.Idiom.Core.Input
import Cplib.DataStructure.Heap.Basic
/-!
ABC141 D - Powerful Discount Tickets
https://atcoder.jp/contests/abc141/tasks/abc141_d

いちばん高い品物を半額にすることを M 回くり返す。

提出用の1ファイルは `scripts/bundle verify/ABC141D.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let m ← sc.nat
  let mut h := Heap.ofArray (fun x y : Nat => decide (x > y)) (← sc.nats n)
  for _ in [0:m] do
    if let some x := h.top? then
      h := h.pop
      h := h.push (x / 2)
  IO.println (h.data.foldl (· + ·) 0)
