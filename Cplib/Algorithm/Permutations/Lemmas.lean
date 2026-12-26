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

/-- permutations に並ぶのは、元のリストの並べ替えだけ。 -/
theorem perm_of_mem_permutations {xs s : List α} (h : s ∈ permutations xs) : s.Perm xs := by
  have key : ∀ (k : Nat) (xs s : List α), xs.length = k → s ∈ permutationsK k xs → s.Perm xs := by
    intro k
    induction k with
    | zero =>
      intro xs s hk hs
      simp [permutationsK] at hs
      simp [hs, List.eq_nil_of_length_eq_zero hk]
    | succ k ih =>
      intro xs s hk hs
      simp only [permutationsK, List.mem_flatMap, List.mem_map] at hs
      obtain ⟨p, hp, t, ht, rfl⟩ := hs
      have hperm := perm_of_mem_selects hp
      have hlen := hperm.length_eq
      simp only [List.length_cons] at hlen
      exact ((ih p.2 t (by omega) ht).cons p.1).trans hperm
  exact key _ xs s rfl h

end Cplib

namespace Cplib.PermutationsCheck

#guard permutations [1, 2, 3] ==
  [[1, 2, 3], [1, 3, 2], [2, 1, 3], [2, 3, 1], [3, 1, 2], [3, 2, 1]]
#guard permutationsK 2 [1, 2, 3] == [[1, 2], [1, 3], [2, 1], [2, 3], [3, 1], [3, 2]]
#guard (permutations (List.range 7)).length == 5040

/-- 昇順から nextPermutation で進めた並びの一覧。 -/
def iter (a : Array Nat) : List (List Nat) := Id.run do
  let mut cur := some a
  let mut out := #[]
  for _ in [0:1000] do
    let some p := cur | break
    out := out.push p.toList
    cur := nextPermutation p
  return out.toList

-- nextPermutation で進めた結果は、permutations と一致（n ≤ 5）。同じ値があれば重複が除かれる。
#guard (List.range 6).all fun n => iter (Array.range n) == permutations (List.range n)
#guard iter #[1, 1, 2, 2] ==
  [[1, 1, 2, 2], [1, 2, 1, 2], [1, 2, 2, 1], [2, 1, 1, 2], [2, 1, 2, 1], [2, 2, 1, 1]]

end Cplib.PermutationsCheck
