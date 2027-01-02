import Cplib.Algorithm.Subsets.Basic
import Mathlib.Data.Nat.Choose.Basic
/-!
部分集合の列挙の性質（提出には使わない）。
-/
namespace Cplib

variable {α : Type}

/-- k 個選ぶ方法は nCk 通り。 -/
theorem length_combinationsList (k : Nat) (xs : List α) :
    (combinationsList k xs).length = Nat.choose xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [combinationsList]
  | cons x xs ih => cases k <;> simp [combinationsList, ih, Nat.choose_succ_succ]

/-- 並ぶのは、元の順番を保った部分列だけ。 -/
theorem sublist_of_mem_combinationsList {k : Nat} {xs s : List α} (h : s ∈ combinationsList k xs) :
    s.Sublist xs := by
  induction xs generalizing k s with
  | nil => cases k <;> simp_all [combinationsList]
  | cons x xs ih =>
    cases k with
    | zero => simp_all [combinationsList]
    | succ k =>
      simp only [combinationsList, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · exact (ih ht).cons₂ x
      · exact (ih h).cons x

/-- 並ぶのは、ちょうど k 個のものだけ。 -/
theorem length_of_mem_combinationsList {k : Nat} {xs s : List α} (h : s ∈ combinationsList k xs) :
    s.length = k := by
  induction xs generalizing k s with
  | nil => cases k <;> simp_all [combinationsList]
  | cons x xs ih =>
    cases k with
    | zero => simp_all [combinationsList]
    | succ k =>
      simp only [combinationsList, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · simp [ih ht]
      · exact ih h

/-- combinations に並ぶものは、List 版に並ぶものと同じ。 -/
theorem mem_combinations {k : Nat} {a s : Array α} :
    s ∈ combinations k a ↔ s.toList ∈ combinationsList k a.toList := by
  simp only [combinations, Array.mem_toArray, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro h
    exact ⟨s.toList, h, by simp⟩

/-- k 個選ぶ方法は nCk 通り。 -/
theorem size_combinations (k : Nat) (a : Array α) :
    (combinations k a).size = Nat.choose a.size k := by
  simp [combinations, length_combinationsList]

/-- combinations に並ぶのは、元の順番を保った部分列だけ。 -/
theorem sublist_of_mem_combinations {k : Nat} {a s : Array α} (h : s ∈ combinations k a) :
    s.toList.Sublist a.toList :=
  sublist_of_mem_combinationsList (mem_combinations.mp h)

/-- combinations に並ぶのは、ちょうど k 個のものだけ。 -/
theorem size_of_mem_combinations {k : Nat} {a s : Array α} (h : s ∈ combinations k a) :
    s.size = k := by
  simpa using length_of_mem_combinationsList (mem_combinations.mp h)

end Cplib

#guard Cplib.powerset #[1, 2, 3] ==
  #[#[], #[1], #[2], #[3], #[1, 2], #[1, 3], #[2, 3], #[1, 2, 3]]
#guard Cplib.combinations 2 #[1, 2, 3] == #[#[1, 2], #[1, 3], #[2, 3]]
#guard (Cplib.powerset (Array.range 10)).size == 2 ^ 10
