-- @snippet sieve: 素数の篩（Lean本体のみ）
/-!
エラトステネスの篩。

- `sieve n`      : 長さ n + 1 の Bool の配列。[i] は i が素数なら true   O(n log log n)
- `primesUpTo n` : n 以下の素数を小さい順に並べる                         O(n log log n)

使い方:
  let isPrime := Cplib.sieve 1000000
  if isPrime[x]! then ...

1つの数だけを調べるなら、スニペット `factor` の primeFactors（O(√n)）でよい。
-/
namespace Cplib

/-- 長さ n + 1 の配列。[i] は i が素数なら true。 -/
def sieve (n : Nat) : Array Bool := Id.run do
  let mut p := ((Array.replicate (n + 1) true).setIfInBounds 0 false).setIfInBounds 1 false
  for i in [2:n+1] do
    if n < i * i then break
    if p.getD i false then
      -- i の倍数 i * k を消す（k < i の分は、もっと小さい素数で消えている）
      for k in [i:n / i + 1] do
        p := p.setIfInBounds (i * k) false
  return p

/-- n 以下の素数を小さい順に並べる。 -/
def primesUpTo (n : Nat) : Array Nat := Id.run do
  let p := sieve n
  let mut res := #[]
  for i in [2:n+1] do
    if p.getD i false then res := res.push i
  return res

end Cplib
