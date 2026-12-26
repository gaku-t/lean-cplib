import Cplib.Math.ModInt.Basic
-- @snippet choosebig: n が大きいときの nCk（modint、k が小さいとき、Lean本体のみ）
/-!
n が大きく（10^9 など）階乗の表を作れないときの二項係数。

- `ModInt.chooseBig n k` : nCk = n(n-1)…(n-k+1) / k!（k > n なら 0）   O(k + log m)

使い方:
  abbrev Mint := Cplib.ModInt 1000000007
  let x : Mint := ModInt.chooseBig 1000000000 200000

注意:
- m は素数で、k は m より小さいこと（k! の逆元をフェルマーの小定理で求めるため）。
  n は m 以上でもよい。
- 1回ごとに O(k) かかる。n が表を作れる大きさ（2×10^6 くらいまで）で何度も呼ぶなら、
  スニペット `comb`（階乗の表、1回 O(1)）を使う。
-/
namespace Cplib

namespace ModInt

/-- nCk = n(n-1)…(n-k+1) / k!（k > n なら 0）。分子と分母を別々に掛け、最後に1回だけ割る。 -/
def chooseBig {m : Nat} (n k : Nat) : ModInt m := Id.run do
  if n < k then return ofNat 0
  let mut num : ModInt m := ofNat 1
  let mut den : ModInt m := ofNat 1
  for i in [0:k] do
    num := num * ofNat (n - i)
    den := den * ofNat (i + 1)
  return num / den

end ModInt

end Cplib
