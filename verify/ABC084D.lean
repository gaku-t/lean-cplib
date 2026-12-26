import Cplib.Idiom.Core.Input
import Cplib.Math.Sieve.Basic
import Cplib.Algorithm.PrefixSum.Basic
/-!
ABC084 D - 2017-like Number
https://atcoder.jp/contests/abc084/tasks/abc084_d

x と (x + 1) / 2 がどちらも素数の x を数える。篩と累積和を使う。

提出用の1ファイルは `scripts/bundle verify/ABC084D.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let q ← sc.nat
  let isPrime := sieve 100000
  let like := (Array.range 100001).map fun x =>
    if x % 2 == 1 && isPrime[x]! && isPrime[(x + 1) / 2]! then 1 else 0
  let c : CumSum Nat := CumSum.ofArray like
  for _ in [0:q] do
    let l ← sc.nat
    let r ← sc.nat
    IO.println (c.sum l (r + 1))
