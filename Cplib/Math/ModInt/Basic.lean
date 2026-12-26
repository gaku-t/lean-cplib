-- @snippet modint: modint（余りの計算、Lean本体のみ）
/-!
法 m の剰余類（modint）。値は常に 0 … m-1 に保つ。

- `a + b`, `a - b`, `-a`, `a * b`   : 法 m での四則（割り算以外）  O(1)
- `a ^ e`（e は自然数）           : 繰り返し二乗法               O(log e)
- `a⁻¹`, `a / b`                   : フェルマーの小定理で逆元     O(log m)
                                     （m が素数で、a が 0 でないときだけ正しい）
- `ModInt.ofNat n`, `ModInt.ofInt z`: 自然数・整数から作る（負の数も可）
- `a.val`                           : 0 … m-1 の自然数として取り出す

使い方:
  abbrev Mint := Cplib.ModInt 998244353
  let a : Mint := 3
  let b : Mint := ModInt.ofNat x
  IO.println (a * b + a⁻¹)

注意: 組み込みの `Fin m` も法 m の足し算・掛け算ができるが、`/` が普通の割り算
（切り捨て）なので modint の代わりには使わないこと。
-/
namespace Cplib

structure ModInt (m : Nat) where
  /-- 0 … m-1 の値。 -/
  val : Nat
  deriving DecidableEq, BEq, Inhabited

namespace ModInt

variable {m : Nat}

/-- 自然数から作る。 -/
@[inline] def ofNat (n : Nat) : ModInt m := ⟨n % m⟩

/-- 整数から作る（負の数は m を足した側に直す）。 -/
@[inline] def ofInt (z : Int) : ModInt m := ⟨(z % (m : Int)).toNat⟩

instance : OfNat (ModInt m) n := ⟨ofNat n⟩
instance : ToString (ModInt m) := ⟨fun a => toString a.val⟩
instance : Repr (ModInt m) := ⟨fun a _ => repr a.val⟩

@[inline] protected def add (a b : ModInt m) : ModInt m :=
  let s := a.val + b.val
  ⟨if s < m then s else s - m⟩

@[inline] protected def sub (a b : ModInt m) : ModInt m :=
  ⟨if b.val ≤ a.val then a.val - b.val else a.val + m - b.val⟩

@[inline] protected def neg (a : ModInt m) : ModInt m :=
  ⟨if a.val = 0 then 0 else m - a.val⟩

@[inline] protected def mul (a b : ModInt m) : ModInt m := ⟨a.val * b.val % m⟩

instance : Add (ModInt m) := ⟨ModInt.add⟩
instance : Sub (ModInt m) := ⟨ModInt.sub⟩
instance : Neg (ModInt m) := ⟨ModInt.neg⟩
instance : Mul (ModInt m) := ⟨ModInt.mul⟩

/-- 繰り返し二乗法の下請け（fuel 回まで）。acc * base ^ e を返す。 -/
def powAux (base acc : ModInt m) : Nat → Nat → ModInt m
  | 0, _ => acc
  | fuel + 1, e =>
    if e = 0 then acc
    else powAux (base * base) (if e % 2 = 1 then acc * base else acc) fuel (e / 2)

/-- a ^ e。 -/
def pow (a : ModInt m) (e : Nat) : ModInt m := powAux a (ofNat 1) (e.log2 + 1) e

instance : HPow (ModInt m) Nat (ModInt m) := ⟨pow⟩

/-- 逆元（m が素数で a ≠ 0 のとき）。a ^ (m - 2)。 -/
def inv (a : ModInt m) : ModInt m := a ^ (m - 2)

instance : Inv (ModInt m) := ⟨inv⟩
instance : Div (ModInt m) := ⟨fun a b => a * b⁻¹⟩

end ModInt

end Cplib
