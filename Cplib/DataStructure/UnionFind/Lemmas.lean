import Cplib.DataStructure.UnionFind.Basic
/-!
Union-Find の性質の証明（提出には使わない）。

いまは Lean 本体の tactic だけで済む性質と、小さな例での計算の確認のみ。
「same が merge の反射推移閉包と一致する」という正しさの証明はこれから足す。
-/
namespace Cplib.UnionFind

/-- 作った直後の要素数は n。 -/
@[simp] theorem size_create (n : Nat) : (create n).size = n := by
  simp [create, size]

/-- merge で要素数は変わらない。 -/
@[simp] theorem size_merge (uf : UnionFind) (a b : Nat) : (uf.merge a b).size = uf.size := by
  obtain ⟨parent, sz⟩ := uf
  simp only [merge, size]
  split <;> simp

/-- findAux は、親が自分自身の要素ではそこで止まる。 -/
theorem findAux_of_parent_eq (parent : Array Nat) (fuel x : Nat)
    (h : parent.getD x x = x) : findAux parent fuel x = x := by
  cases fuel <;> simp [findAux, h]

/-- 作った直後は、どの要素も自分自身が代表元。 -/
@[simp] theorem find_create (n a : Nat) : (create n).find a = a := by
  unfold find
  apply findAux_of_parent_eq
  simp only [create, Array.getD_eq_getD_getElem?, Array.getElem?_range]
  split <;> simp_all

/-- 作った直後は、異なる要素は別の集合。 -/
theorem same_create (n a b : Nat) : (create n).same a b = (a == b) := by
  simp [same]

/-- 小さな例: 0-1, 2-3, 1-3 をつなぐと 0 と 2 が同じ集合、4 は別。 -/
example : ((((create 5).merge 0 1).merge 2 3).merge 1 3).same 0 2 = true := by decide
example : ((((create 5).merge 0 1).merge 2 3).merge 1 3).same 0 4 = false := by decide
example : ((((create 5).merge 0 1).merge 2 3).merge 1 3).groupSize 2 = 4 := by decide
-- groups は for ループなのでカーネルで評価できない。#guard（実行して確かめる）で確認する
#guard (((create 5).merge 3 1).merge 0 4).groups == #[#[0, 4], #[1, 3], #[2]]

end Cplib.UnionFind
