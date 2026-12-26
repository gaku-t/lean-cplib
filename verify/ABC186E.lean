import Cplib.Idiom.Core.Input
import Cplib.Math.ExtGcd.Basic
/-!
ABC186 E - Throne
https://atcoder.jp/contests/abc186/tasks/abc186_e

S + K x ≡ 0 (mod N) の最小の x ≥ 0。g = gcd(K, N) で全体を割ってから、
K の逆元を掛ける（割った後の N は素数とは限らないので extGcd を使う）。

提出用の1ファイルは `scripts/bundle verify/ABC186E.lean` で作る。
-/
open Cplib

def solve (n s k : Nat) : Option Nat :=
  let g := Nat.gcd k n
  if s % g != 0 then none
  else
    let n := n / g
    let s := s / g
    let k := k / g
    (invMod k n).map fun x => (n - s % n) * x % n

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let t ← sc.nat
  for _ in [0:t] do
    let n ← sc.nat
    let s ← sc.nat
    let k ← sc.nat
    match solve n s k with
    | some x => IO.println x
    | none => IO.println "-1"
