import Cplib.Idiom.Core.Input
import Cplib.Algorithm.PrefixSum.Basic
/-!
ABC106 D - AtCoder Express 2
https://atcoder.jp/contests/abc106/tasks/abc106_d

列車 (l, r) を表の 1 マスとし、行 [p, q]・列 [p, q] の和を求める。2次元の累積和を使う。

提出用の1ファイルは `scripts/bundle verify/ABC106D.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let m ← sc.nat
  let q ← sc.nat
  let mut t : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
  for _ in [0:m] do
    let l ← sc.nat
    let r ← sc.nat
    t := t.modify (l - 1) fun row => row.modify (r - 1) (· + 1)
  let c := CumSum2D.ofArray t
  let mut out := ""
  for _ in [0:q] do
    let a ← sc.nat
    let b ← sc.nat
    out := out ++ toString (c.sum (a - 1) (a - 1) b b) ++ "\n"
  IO.print out
