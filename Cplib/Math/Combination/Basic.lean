import Cplib.Math.ModInt.Basic
-- @snippet comb: 二項係数 nCr（modint、階乗の表、Lean本体のみ）
/-!
法 m での二項係数など。0! … n! とその逆元を表にして、1回 O(1) で答える。

- `Combination.create n`  : 0 … n の階乗と、その逆元の表を作る           O(n + log m)
- `c.choose n k`          : nCk（k > n なら 0）                          O(1)
- `c.perm n k`            : nPk = n! / (n-k)!（k > n なら 0）            O(1)
- `c.multichoose n k`     : nHk = (n+k-1)Ck（重複組合せ。n = k = 0 なら 1）O(1)
- `c.fact n`, `c.invFact n`: n! と 1/n!                                   O(1)

使い方:
  abbrev Mint := Cplib.ModInt 998244353
  let c : Combination 998244353 := Combination.create 200000
  IO.println (c.choose 5 2)   -- 10

注意:
- m は素数で、表の大きさ n は m より小さいこと（逆元をフェルマーの小定理で求めるため）。
- 表より大きい n を渡すと、`[ ]!` の範囲外で PANIC を出す（値は 0 になる）。
  `multichoose n k` が使うのは n+k-1 まで。
-/
namespace Cplib

structure Combination (m : Nat) where
  /-- `facts[i] = i!` -/
  facts : Array (ModInt m)
  /-- `invFacts[i] = 1 / i!` -/
  invFacts : Array (ModInt m)

namespace Combination

variable {m : Nat}

/-- 0 … n の階乗と、その逆元の表を作る。逆元は n! の逆元を1回だけ求め、
`1/(i-1)! = 1/i! × i` で下へたどる。 -/
def create (n : Nat) : Combination m := Id.run do
  let mut facts : Array (ModInt m) := Array.emptyWithCapacity (n + 1)
  facts := facts.push (ModInt.ofNat 1)
  for i in [1:n+1] do
    facts := facts.push (facts[i - 1]! * ModInt.ofNat i)
  let mut invFacts : Array (ModInt m) := Array.replicate (n + 1) (ModInt.ofNat 1)
  invFacts := invFacts.set! n (facts[n]!)⁻¹
  for j in [0:n] do
    let i := n - j  -- i = n, n-1, …, 1
    invFacts := invFacts.set! (i - 1) (invFacts[i]! * ModInt.ofNat i)
  return ⟨facts, invFacts⟩

/-- n! -/
@[inline] def fact (c : Combination m) (n : Nat) : ModInt m := c.facts[n]!

/-- 1 / n! -/
@[inline] def invFact (c : Combination m) (n : Nat) : ModInt m := c.invFacts[n]!

/-- nCk（k > n なら 0）。 -/
@[inline] def choose (c : Combination m) (n k : Nat) : ModInt m :=
  if k ≤ n then c.fact n * c.invFact k * c.invFact (n - k) else ModInt.ofNat 0

/-- nPk = n! / (n-k)!（k > n なら 0）。 -/
@[inline] def perm (c : Combination m) (n k : Nat) : ModInt m :=
  if k ≤ n then c.fact n * c.invFact (n - k) else ModInt.ofNat 0

/-- nHk = (n+k-1)Ck（n 種類から重複を許して k 個選ぶ）。n = k = 0 なら 1。 -/
@[inline] def multichoose (c : Combination m) (n k : Nat) : ModInt m :=
  if n = 0 then (if k = 0 then ModInt.ofNat 1 else ModInt.ofNat 0)
  else c.choose (n + k - 1) k

end Combination

end Cplib
