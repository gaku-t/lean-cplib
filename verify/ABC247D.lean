import Cplib.Idiom.Core.Input
import Cplib.Idiom.Core.Output
import Cplib.DataStructure.Deque.Basic
/-!
ABC247 D - Cylinder
https://atcoder.jp/contests/abc247/tasks/abc247_d

同じ数のボールを (数, 個数) にまとめて両端キューに入れる。
取り出しが途中で終わったら、残りの個数を先頭に戻す。

提出用の1ファイルは `scripts/bundle verify/ABC247D.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let t ← sc.nat
  let mut q : Deque (Nat × Nat) := .empty
  let mut out := #[]
  for _ in [0:t] do
    if (← sc.nat) == 1 then
      let x ← sc.nat
      let c ← sc.nat
      q := q.pushBack (x, c)
    else
      let mut c ← sc.nat
      let mut sum := 0
      while c > 0 do
        let some ((x, k), q') := q.popFront? | break
        q := q'
        let u := min c k
        sum := sum + x * u
        c := c - u
        if u < k then q := q.pushFront (x, k - u)
      out := out.push sum
  printLines out
