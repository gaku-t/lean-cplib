import Cplib.Algorithm.Bisect.Basic
/-!
二分探索の正しさの証明（提出には使わない）。
-/
namespace Cplib

/-- 答えは [lo, hi] に入る。 -/
theorem firstTrue_mem (lo hi : Nat) (p : Nat → Bool) (h : lo ≤ hi) :
    lo ≤ firstTrue lo hi p ∧ firstTrue lo hi p ≤ hi := by
  induction lo, hi using firstTrue.induct (p := p) with
  | case1 lo hi hlt mid hp ih =>
    rw [firstTrue]; simp only [hlt, dite_true]
    rw [if_pos hp]
    have : lo ≤ firstTrue lo ((lo + hi) / 2) p ∧ firstTrue lo ((lo + hi) / 2) p ≤ (lo + hi) / 2 :=
      ih (by omega)
    omega
  | case2 lo hi hlt mid hp ih =>
    rw [firstTrue]; simp only [hlt, dite_true]
    rw [if_neg hp]
    have : (lo + hi) / 2 + 1 ≤ firstTrue ((lo + hi) / 2 + 1) hi p ∧ firstTrue ((lo + hi) / 2 + 1) hi p ≤ hi :=
      ih (by omega)
    omega
  | case3 lo hi hlt => rw [firstTrue]; simp [hlt, h]

/-- p が単調なら、答えより前は false、答え以降は true。 -/
theorem firstTrue_spec (lo hi : Nat) (p : Nat → Bool)
    (mono : ∀ i j, i ≤ j → p i = true → p j = true) (i : Nat) (hl : lo ≤ i) (hh : i < hi) :
    p i = true ↔ firstTrue lo hi p ≤ i := by
  induction lo, hi using firstTrue.induct (p := p) with
  | case1 lo hi hlt mid hp ih =>
    rw [firstTrue]; simp only [hlt, dite_true]
    rw [if_pos hp]
    by_cases hi' : i < mid
    · exact ih hl hi'
    · have : lo ≤ firstTrue lo ((lo + hi) / 2) p ∧ firstTrue lo ((lo + hi) / 2) p ≤ (lo + hi) / 2 :=
        firstTrue_mem _ _ p (by omega)
      exact ⟨fun _ => by omega, fun _ => mono mid i (by omega) hp⟩
  | case2 lo hi hlt mid hp ih =>
    rw [firstTrue]; simp only [hlt, dite_true]
    rw [if_neg hp]
    by_cases hi' : mid + 1 ≤ i
    · exact ih hi' hh
    · have : (lo + hi) / 2 + 1 ≤ firstTrue ((lo + hi) / 2 + 1) hi p ∧ firstTrue ((lo + hi) / 2 + 1) hi p ≤ hi :=
        firstTrue_mem _ _ p (by omega)
      exact ⟨fun h => absurd (mono i mid (by omega) h) hp, fun _ => by omega⟩
  | case3 lo hi hlt => omega

end Cplib

-- 個数を数える素朴な計算と一致（範囲外の値・重複・空の配列を含む）。
#guard [#[], #[3], #[1, 3, 3, 5], #[2, 2, 2], #[0, 1, 4, 4, 4, 7, 9]].all fun a =>
  (List.range 11).all fun x =>
    Cplib.bisectLeft a x == (a.filter (· < x)).size &&
      Cplib.bisectRight a x == (a.filter (· ≤ x)).size
#guard Cplib.firstTrue 0 1000 (fun x => x * x ≥ 50) == 8
