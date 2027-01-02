import Cplib.Algorithm.Permutations.Basic
/-!
順列の列挙の性質（提出には使わない）。
-/
namespace Cplib

variable {α : Type}

/-- 選んだものを先頭に戻すと、元のリストの並べ替えになる。 -/
theorem perm_of_mem_selects {xs : List α} {p : α × List α} (h : p ∈ selects xs) :
    (p.1 :: p.2).Perm xs := by
  induction xs generalizing p with
  | nil => simp [selects] at h
  | cons x xs ih =>
    simp only [selects, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q, hq, rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.swap x q.1 q.2).trans ((ih hq).cons x)

/-- permutationsKList で全部の要素を選ぶと、並ぶのは元のリストの並べ替えだけ。 -/
theorem perm_of_mem_permutationsKList {k : Nat} {xs s : List α} (hk : xs.length = k)
    (hs : s ∈ permutationsKList k xs) : s.Perm xs := by
  induction k generalizing xs s with
  | zero =>
    simp [permutationsKList] at hs
    simp [hs, List.eq_nil_of_length_eq_zero hk]
  | succ k ih =>
    simp only [permutationsKList, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨p, hp, t, ht, rfl⟩ := hs
    have hperm := perm_of_mem_selects hp
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    exact ((ih (by omega) ht).cons p.1).trans hperm

/-- permutations に並ぶのは、元の配列の並べ替えだけ。 -/
theorem perm_of_mem_permutations {a s : Array α} (h : s ∈ permutations a) :
    s.toList.Perm a.toList := by
  simp only [permutations, permutationsK, Array.mem_toArray, List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact perm_of_mem_permutationsKList (by simp) ht

end Cplib

namespace Cplib.PermutationsCheck

#guard permutations #[1, 2, 3] ==
  #[#[1, 2, 3], #[1, 3, 2], #[2, 1, 3], #[2, 3, 1], #[3, 1, 2], #[3, 2, 1]]
#guard permutationsK 2 #[1, 2, 3] == #[#[1, 2], #[1, 3], #[2, 1], #[2, 3], #[3, 1], #[3, 2]]
#guard permutations (#[] : Array Nat) == #[#[]]
#guard (permutations (Array.range 7)).size == 5040

/-- 昇順から nextPermutation で進めた並びの一覧。 -/
def iter (a : Array Nat) : Array (Array Nat) := Id.run do
  let mut cur := some a
  let mut out := #[]
  for _ in [0:1000] do
    let some p := cur | break
    out := out.push p
    cur := nextPermutation p
  return out

-- nextPermutation で進めた結果は、permutations と一致（n ≤ 5）。同じ値があれば重複が除かれる。
#guard (List.range 6).all fun n => iter (Array.range n) == permutations (Array.range n)
#guard iter #[1, 1, 2, 2] ==
  #[#[1, 1, 2, 2], #[1, 2, 1, 2], #[1, 2, 2, 1], #[2, 1, 1, 2], #[2, 1, 2, 1], #[2, 2, 1, 1]]

end Cplib.PermutationsCheck
