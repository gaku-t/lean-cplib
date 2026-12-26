import Cplib.Math.ExtGcd.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
拡張ユークリッドの互除法の正しさの証明（提出には使わない）。
-/
namespace Cplib

/-- 1つ目の値は最大公約数。 -/
theorem extGcd_fst (a b : Nat) : (extGcd a b).1 = Nat.gcd a b := by
  induction a, b using extGcd.induct with
  | case1 a => simp [extGcd]
  | case2 a b h _ _ _ _ _ ih =>
    rw [extGcd]
    simp only [h, dite_false]
    rw [ih, Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]

/-- a * x + b * y = g（ベズーの等式）。 -/
theorem extGcd_bezout (a b : Nat) :
    (a : Int) * (extGcd a b).2.1 + b * (extGcd a b).2.2 = (extGcd a b).1 := by
  induction a, b using extGcd.induct with
  | case1 a => simp [extGcd]
  | case2 a b h _ _ _ _ _ ih =>
    rw [extGcd]
    simp only [h, dite_false]
    have e : (a : Int) = b * (a / b : Nat) + (a % b : Nat) := by
      exact_mod_cast (Nat.div_add_mod a b).symm
    linear_combination ih + (extGcd b (a % b)).2.2 * e

end Cplib

/-! ## 計算の確認（`#guard` はビルド時に実行され、偽ならエラー） -/

namespace Cplib.ExtGcdCheck

#guard extGcd 30 18 == (6, -1, 2)

-- 逆元（素数でない mod も含む、2 ≤ m ≤ 40）。互いに素でなければ none。
#guard (List.range 41).all fun m => m < 2 || (List.range 60).all fun a =>
  match invMod a m with
  | some x => Nat.gcd a m == 1 && x < m && a * x % m == 1
  | none => Nat.gcd a m != 1

end Cplib.ExtGcdCheck
