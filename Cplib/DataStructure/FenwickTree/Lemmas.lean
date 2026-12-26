import Cplib.DataStructure.FenwickTree.Basic
/-!
Fenwick 木の性質の証明（提出には使わない）。

いまは Lean 本体の tactic だけで済む性質と、小さな例での計算の確認のみ。
「prefixSum r が a[0..r) の和に等しい」という正しさの証明はこれから足す。
mathlib が必要な証明を足すときは `import Mathlib.…` をここに書いてよい
（Basic.lean には書かない）。
-/
namespace Cplib.FenwickTree

variable {α : Type}

/-- 作った直後の要素数は n。 -/
@[simp] theorem size_create [Zero α] (n : Nat) : (create (α := α) n).size = n := by
  simp [create, size]

/-- addAux で配列の長さは変わらない。 -/
@[simp] theorem size_addAux [Add α] (x : α) (fuel : Nat) (d : Array α) (j : Nat) :
    (addAux x fuel d j).size = d.size := by
  induction fuel generalizing d j with
  | zero => simp [addAux]
  | succ k ih =>
    simp only [addAux]
    split
    · rfl
    · rw [ih]; simp

/-- add で要素数は変わらない。 -/
@[simp] theorem size_add [Add α] (ft : FenwickTree α) (i : Nat) (x : α) :
    (ft.add i x).size = ft.size := by
  simp [add, size]

/-- 0 個の和は 0。 -/
@[simp] theorem prefixSum_zero [Add α] [Zero α] (ft : FenwickTree α) :
    ft.prefixSum 0 = 0 := by
  simp [prefixSum, prefixAux]

/-- 小さい正の数では最下位ビットが正（一般の場合の証明はこれから）。 -/
theorem lowbit_pos_of_lt_64 : ∀ j, j < 64 → 0 < j → 0 < lowbit j := by decide

/-- 小さな例: a = [0, 0, 3, 0, 1] の和の確認。 -/
example : (((create (α := Nat) 5).add 2 3).add 4 1).prefixSum 5 = 4 := by decide
example : (((create (α := Nat) 5).add 2 3).add 4 1).sum 3 5 = 1 := by decide
example : (ofArray #[1, 2, 3, 4, 5]).prefixSum 4 = 10 := by decide

end Cplib.FenwickTree
