import Cplib.Idiom.Core.Input
import Cplib.Math.ModInt.Basic
/-!
ABC156 D - Bouquet
https://atcoder.jp/contests/abc156/tasks/abc156_d

答えは 2^n - 1 - C(n, a) - C(n, b)（10^9+7 で割った余り）。
n が最大 10^9 なので、C(n, k) は n(n-1)…(n-k+1) / k! で計算する（k は最大 2×10^5）。
累乗・引き算（負になる）・掛け算・逆元を全部使うので、modint の確認にちょうどよい。

提出用の1ファイルは `scripts/bundle verify/ABC156D.lean` で作る。
-/
open Cplib

abbrev Mint := ModInt 1000000007

/-- C(n, k) = n(n-1)…(n-k+1) / k!。 -/
def choose (n k : Nat) : Mint := Id.run do
  let mut num : Mint := 1
  let mut den : Mint := 1
  for i in [0:k] do
    num := num * ModInt.ofNat (n - i)
    den := den * ModInt.ofNat (i + 1)
  return num / den

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let a ← sc.nat
  let b ← sc.nat
  let ans : Mint := (2 : Mint) ^ n - 1 - choose n a - choose n b
  IO.println ans
