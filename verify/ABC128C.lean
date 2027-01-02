import Cplib.Idiom.Core.Input
import Cplib.Algorithm.Subsets.Basic
/-!
ABC128 C - Switches
https://atcoder.jp/contests/abc128/tasks/abc128_c

on にするスイッチの部分集合を全部試す。

提出用の1ファイルは `scripts/bundle verify/ABC128C.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let m ← sc.nat
  let mut bulbs := #[]
  for _ in [0:m] do
    let k ← sc.nat
    bulbs := bulbs.push (← sc.nats k)
  let ps ← sc.nats m
  let mut ans := 0
  for on in powerset (Array.range n) do
    let ok := (bulbs.zip ps).all fun (ss, p) =>
      (ss.filter fun s => on.contains (s - 1)).size % 2 == p
    if ok then ans := ans + 1
  IO.println ans
