import Cplib.Idiom.Core.Input
import Cplib.Math.Combination.Basic
/-!
ABC167 E - Colorful Blocks
https://atcoder.jp/contests/abc167/tasks/abc167_e

隣り合う同じ色の組がちょうど i 組の塗り方は、ブロック列を N-i 個のかたまりに分けて
（区切り方は (N-1)Ci 通り）、かたまりを隣と違う色で塗る（M × (M-1)^(N-1-i) 通り）。
答えはこれを i = 0 … K で足したもの（998244353 で割った余り）。
nCr の表と累乗を使うので、Combination の確認にちょうどよい。

提出用の1ファイルは `scripts/bundle verify/ABC167E.lean` で作る。
-/
open Cplib

abbrev P := 998244353
abbrev Mint := ModInt P

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let m ← sc.nat
  let k ← sc.nat
  let c : Combination P := Combination.create n
  let mut ans : Mint := 0
  for i in [0:k+1] do
    ans := ans + ModInt.ofNat m * (ModInt.ofNat (m - 1) : Mint) ^ (n - 1 - i) * c.choose (n - 1) i
  IO.println ans
