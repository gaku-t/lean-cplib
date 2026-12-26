import Cplib.Idiom.Core.Input
import Cplib.Math.ChooseBig.Basic
/-!
ABC156 D - Bouquet（`ModInt.chooseBig` を使う版）
https://atcoder.jp/contests/abc156/tasks/abc156_d

答えは 2^n - 1 - C(n, a) - C(n, b)（10^9+7 で割った余り）。
n が最大 10^9 で階乗の表を作れないので、chooseBig（1回 O(k)）で求める。
modint だけで書いた版は verify/ABC156D.lean。

提出用の1ファイルは `scripts/bundle verify/ABC156DChooseBig.lean` で作る。
-/
open Cplib

abbrev Mint := ModInt 1000000007

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let a ← sc.nat
  let b ← sc.nat
  let ans : Mint := (2 : Mint) ^ n - 1 - ModInt.chooseBig n a - ModInt.chooseBig n b
  IO.println ans
