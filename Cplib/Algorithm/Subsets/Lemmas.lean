import Cplib.Algorithm.Subsets.Basic
import Mathlib.Data.Nat.Choose.Basic
/-!
部分集合の列挙の性質（提出には使わない）。
-/
namespace Cplib

variable {α : Type}

/-- k 個選ぶ方法は nCk 通り。 -/
theorem length_combinations (k : Nat) (xs : List α) :
    (combinations k xs).length = Nat.choose xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [combinations]
  | cons x xs ih => cases k <;> simp [combinations, ih, Nat.choose_succ_succ]

/-- 並ぶのは、元の順番を保った部分列だけ。 -/
theorem sublist_of_mem_combinations {k : Nat} {xs s : List α} (h : s ∈ combinations k xs) :
    s.Sublist xs := by
  induction xs generalizing k s with
  | nil => cases k <;> simp_all [combinations]
  | cons x xs ih =>
    cases k with
    | zero => simp_all [combinations]
    | succ k =>
      simp only [combinations, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · exact (ih ht).cons₂ x
      · exact (ih h).cons x

/-- 並ぶのは、ちょうど k 個のものだけ。 -/
theorem length_of_mem_combinations {k : Nat} {xs s : List α} (h : s ∈ combinations k xs) :
    s.length = k := by
  induction xs generalizing k s with
  | nil => cases k <;> simp_all [combinations]
  | cons x xs ih =>
    cases k with
    | zero => simp_all [combinations]
    | succ k =>
      simp only [combinations, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · simp [ih ht]
      · exact ih h

end Cplib

#guard Cplib.powerset [1, 2, 3] == [[], [1], [2], [3], [1, 2], [1, 3], [2, 3], [1, 2, 3]]
#guard (Cplib.powerset (List.range 10)).length == 2 ^ 10
