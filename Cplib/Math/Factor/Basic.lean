-- @snippet factor: 素因数分解・約数列挙（試し割り、Lean本体のみ）
/-!
試し割りによる素因数分解と約数列挙。どちらも O(√n)（n が 10^12 くらいまで）。

- `primeFactors n` : 素因数を小さい順に重複ありで並べる。840 → #[2, 2, 2, 3, 5, 7]
- `factorize n`    : (素数, 指数) の配列。               840 → #[(2, 3), (3, 1), (5, 1), (7, 1)]
- `divisors n`     : 約数を小さい順に並べる。             12 → #[1, 2, 3, 4, 6, 12]

n = 0 ではどれも空、n = 1 では素因数は空、約数は #[1]。
-/
namespace Cplib

/-- f 以上の数で n を割っていく（n ≥ 1、fuel 回まで）。 -/
def primeFactorsAux : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, n, _, acc => if n ≤ 1 then acc else acc.push n
  | fuel + 1, n, f, acc =>
    if n < f * f then (if n ≤ 1 then acc else acc.push n)
    else if n % f = 0 then primeFactorsAux fuel (n / f) f (acc.push f)
    else primeFactorsAux fuel n (if f = 2 then 3 else f + 2) acc

/-- 素因数を小さい順に、重複ありで並べる。 -/
def primeFactors (n : Nat) : Array Nat := primeFactorsAux n n 2 #[]

/-- 素因数分解。(素数, 指数) を素数の小さい順に並べる。 -/
def factorize (n : Nat) : Array (Nat × Nat) := Id.run do
  let mut res : Array (Nat × Nat) := #[]
  for p in primeFactors n do
    match res.back? with
    | some (q, e) => if q = p then res := res.pop.push (p, e + 1) else res := res.push (p, 1)
    | none => res := res.push (p, 1)
  return res

/-- i 以上で i * i ≤ n の約数 i と、その相手 n / i を集める。 -/
def divisorsAux (n : Nat) : Nat → Nat → Array Nat → Array Nat → Array Nat
  | 0, _, small, large => small ++ large.reverse
  | fuel + 1, i, small, large =>
    if n < i * i then small ++ large.reverse
    else if n % i = 0 then
      divisorsAux n fuel (i + 1) (small.push i) (if i * i = n then large else large.push (n / i))
    else divisorsAux n fuel (i + 1) small large

/-- 約数を小さい順に並べる。 -/
def divisors (n : Nat) : Array Nat := divisorsAux n n 1 #[] #[]

end Cplib
