import Cplib.Math.ModInt.Basic
/-!
modint の性質の証明（提出には使わない）。

足し算・引き算・掛け算が「普通に計算して m で割った余り」と一致すること
（値が 0 … m-1 に入っている前提で）と、小さな例での計算の確認。
逆元が本当に逆元になること（フェルマーの小定理）の証明はこれから足す。
-/
namespace Cplib.ModInt

variable {m : Nat}

/-- 自然数から作った値は 0 … m-1 に入る。 -/
theorem val_ofNat_lt (h : 0 < m) (n : Nat) : (ofNat n : ModInt m).val < m :=
  Nat.mod_lt _ h

/-- 足し算は、普通に足して m で割った余り。 -/
theorem val_add (a b : ModInt m) (ha : a.val < m) (hb : b.val < m) :
    (a + b).val = (a.val + b.val) % m := by
  show (ModInt.add a b).val = _
  simp only [ModInt.add]
  split
  · rw [Nat.mod_eq_of_lt ‹_›]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- 引き算は、m を足してから引き、m で割った余り。 -/
theorem val_sub (a b : ModInt m) (ha : a.val < m) (hb : b.val < m) :
    (a - b).val = (a.val + (m - b.val)) % m := by
  show (ModInt.sub a b).val = _
  simp only [ModInt.sub]
  split
  · rw [show a.val + (m - b.val) = (a.val - b.val) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- 掛け算は、普通に掛けて m で割った余り。 -/
theorem val_mul (a b : ModInt m) : (a * b).val = a.val * b.val % m := rfl

/-- 演算の結果も 0 … m-1 に入る（足し算）。 -/
theorem val_add_lt (a b : ModInt m) (ha : a.val < m) (hb : b.val < m) : (a + b).val < m := by
  rw [val_add a b ha hb]; exact Nat.mod_lt _ (by omega)

/-- 演算の結果も 0 … m-1 に入る（掛け算）。 -/
theorem val_mul_lt (h : 0 < m) (a b : ModInt m) : (a * b).val < m := by
  rw [val_mul]; exact Nat.mod_lt _ h

/-- 小さな例（法 7）。 -/
example : ((3 : ModInt 7) + 5).val = 1 := by decide
example : ((3 : ModInt 7) - 5).val = 5 := by decide
example : (-(3 : ModInt 7)).val = 4 := by decide
example : ((3 : ModInt 7) * 5).val = 1 := by decide
example : (ModInt.ofInt (-10) : ModInt 7).val = 4 := by decide

-- 累乗と逆元は Nat.log2 を使うのでカーネルでは評価しにくい。#guard（実行して確かめる）で確認する
#guard ((2 : ModInt 7) ^ 10).val == 2
#guard ((3 : ModInt 7)⁻¹).val == 5
#guard ((2 : ModInt 998244353)⁻¹ * 2).val == 1
#guard ((3 : ModInt 998244353) ^ 998244352).val == 1
#guard ((1 : ModInt 998244353) / 3 * 3).val == 1
#guard ((5 : ModInt 1000000007) ^ 0).val == 1

end Cplib.ModInt
