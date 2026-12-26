-- @snippet extgcd: 拡張ユークリッドの互除法・mod の逆元（Lean本体のみ）
/-!
拡張ユークリッドの互除法。mod が素数でないときの逆元もこれで求める。

- `extGcd a b` : (g, x, y) を返す。g = gcd(a, b)、a * x + b * y = g    O(log min(a, b))
- `invMod a m` : a * x ≡ 1 (mod m) となる x（0 ≤ x < m）。
                 a と m が互いに素でなければ none（m は素数でなくてよい）

使い方:
  let (g, x, y) := Cplib.extGcd 30 18   -- (6, -1, 2)
  match Cplib.invMod 3 10 with
  | some x => IO.println x              -- 7
  | none => IO.println "-1"
-/
namespace Cplib

/-- (g, x, y) を返す。g = gcd(a, b)、a * x + b * y = g。 -/
def extGcd (a b : Nat) : Nat × Int × Int :=
  if h : b = 0 then (a, 1, 0)
  else
    have : a % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
    let (g, x, y) := extGcd b (a % b)
    (g, y, x - (a / b : Nat) * y)
termination_by b

/-- mod m での a の逆元。a と m が互いに素でなければ none。 -/
def invMod (a m : Nat) : Option Nat :=
  let (g, x, _) := extGcd (a % m) m
  if g = 1 then some (x % (m : Int)).toNat else none

end Cplib
