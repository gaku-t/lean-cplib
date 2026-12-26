import Cplib.DataStructure.Heap.Basic
/-!
優先度付きキューの性質（提出には使わない）。

要素数の証明と、整列した結果との突き合わせ。
-/
namespace Cplib.Heap

variable {α : Type}

theorem size_siftUp (lt : α → α → Bool) (fuel : Nat) (d : Array α) (i : Nat) :
    (siftUp lt fuel d i).size = d.size := by
  induction fuel generalizing d i with
  | zero => rfl
  | succ fuel ih =>
    simp only [siftUp]
    repeat' split
    all_goals simp [ih]

theorem size_siftDown (lt : α → α → Bool) (fuel : Nat) (d : Array α) (i : Nat) :
    (siftDown lt fuel d i).size = d.size := by
  induction fuel generalizing d i with
  | zero => rfl
  | succ fuel ih =>
    simp only [siftDown]
    repeat' split
    all_goals simp [ih]

/-- 追加すると要素数が 1 増える。 -/
theorem size_push (h : Heap α) (x : α) : (h.push x).size = h.size + 1 := by
  simp [push, size, size_siftUp]

/-- 先頭を捨てると要素数が 1 減る（空なら 0 のまま）。 -/
theorem size_pop (h : Heap α) : h.pop.size = h.size - 1 := by
  simp [pop, size, size_siftDown]

end Cplib.Heap

namespace Cplib.Heap.Check

def drain (h : Heap Nat) : List Nat := Id.run do
  let mut h := h
  let mut out := #[]
  for _ in [0:h.size] do
    if let some x := h.top? then out := out.push x
    h := h.pop
  return out.toList

-- 取り出した順が、整列した結果と一致（重複あり、n ≤ 40）。
#guard (List.range 41).all fun n =>
  let a := (Array.range n).map fun i => i * 37 % 23
  drain (Heap.ofArray (· < ·) a) == a.toList.mergeSort (· ≤ ·) &&
    drain (Heap.ofArray (· > ·) a) == a.toList.mergeSort (· ≥ ·)

end Cplib.Heap.Check
