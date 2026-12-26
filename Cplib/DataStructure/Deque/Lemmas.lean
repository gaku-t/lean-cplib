import Cplib.DataStructure.Deque.Basic
/-!
両端キューの性質（提出には使わない）。

「先頭から i 番目」（get?）が、各操作のあとで期待どおりになることの証明と、
リストで書いた素朴な実装との突き合わせ。
-/
namespace Cplib.Deque

variable {α : Type}

/-- 正しい状態: 先頭の位置が入れ物の中にあり、要素数が入れ物の大きさ以下。 -/
def WF (q : Deque α) : Prop := q.head < q.buf.size ∧ q.size ≤ q.buf.size

theorem mod_cases {a c : Nat} (h : a < 2 * c) : a % c = if a < c then a else a - c := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem wf_empty : (empty : Deque α).WF := by simp [WF, empty]

theorem size_reserve (q : Deque α) : q.reserve.size = q.size := by
  unfold reserve; split <;> rfl

theorem wf_reserve {q : Deque α} (h : q.WF) : q.reserve.WF := by
  unfold reserve; split
  · exact h
  · have := h.2; simp only [WF, Array.size_ofFn]; omega

theorem lt_reserve {q : Deque α} (h : q.WF) : q.reserve.size < q.reserve.buf.size := by
  unfold reserve; split
  · assumption
  · have := h.2; simp only [Array.size_ofFn]; omega

/-- 入れ物を大きくしても、中身は変わらない。 -/
theorem get?_reserve {q : Deque α} (h : q.WF) (i : Nat) : q.reserve.get? i = q.get? i := by
  unfold reserve; split
  · rfl
  · have := h.2
    by_cases hi : i < q.size
    · have h1 : i < 2 * q.buf.size + 1 := by omega
      simp [get?, hi, Nat.mod_eq_of_lt h1, Array.getD, h1]
    · simp [get?, hi]

/-- 追加すると要素数が 1 増える。 -/
theorem size_pushBack (q : Deque α) (x : α) : (q.pushBack x).size = q.size + 1 := by
  simp [pushBack, size_reserve]

theorem size_pushFront (q : Deque α) (x : α) : (q.pushFront x).size = q.size + 1 := by
  simp [pushFront, size_reserve]

theorem wf_pushBack {q : Deque α} (h : q.WF) (x : α) : (q.pushBack x).WF := by
  have h1 := wf_reserve h
  have h2 := lt_reserve h
  simp only [WF, pushBack, Array.size_setIfInBounds] at *
  omega

theorem wf_pushFront {q : Deque α} (h : q.WF) (x : α) : (q.pushFront x).WF := by
  have h2 := lt_reserve h
  simp only [WF, pushFront, Array.size_setIfInBounds] at *
  exact ⟨Nat.mod_lt _ (by omega), by omega⟩

/-- 末尾に追加: 最後が x になり、ほかは変わらない。 -/
theorem get?_pushBack {q : Deque α} (h : q.WF) (x : α) (i : Nat) :
    (q.pushBack x).get? i = if i = q.size then some x else q.get? i := by
  rw [← get?_reserve h, ← size_reserve q]
  have h1 := wf_reserve h
  have h2 := lt_reserve h
  simp only [pushBack]
  generalize q.reserve = r at *
  obtain ⟨buf, head, size⟩ := r
  simp only [WF] at h1 h2
  simp only [get?, Array.size_setIfInBounds]
  by_cases hi : i < size
  · have e1 := mod_cases (a := head + i) (c := buf.size) (by omega)
    have e2 := mod_cases (a := head + size) (c := buf.size) (by omega)
    have hne : (head + size) % buf.size ≠ (head + i) % buf.size := by
      rw [e1, e2]; split <;> split <;> omega
    have hlt : (head + i) % buf.size < buf.size := Nat.mod_lt _ (by omega)
    simp [hi, show i < size + 1 by omega, show i ≠ size by omega, Array.getD, hlt, hne]
  · by_cases he : i = size
    · subst he
      have hlt : (head + i) % buf.size < buf.size := Nat.mod_lt _ (by omega)
      simp [Array.getD, hlt]
    · simp [hi, he, show ¬ i < size + 1 by omega]

/-- 先頭に追加: 0 番目が x になり、ほかは 1 つ後ろへずれる。 -/
theorem get?_pushFront {q : Deque α} (h : q.WF) (x : α) (i : Nat) :
    (q.pushFront x).get? i = if i = 0 then some x else q.get? (i - 1) := by
  rw [← get?_reserve h]
  have h1 := wf_reserve h
  have h2 := lt_reserve h
  simp only [pushFront]
  generalize q.reserve = r at *
  obtain ⟨buf, head, size⟩ := r
  simp only [WF] at h1 h2
  simp only [get?, Array.size_setIfInBounds]
  have e0 := mod_cases (a := head + buf.size - 1) (c := buf.size) (by omega)
  have hp : (head + buf.size - 1) % buf.size < buf.size := Nat.mod_lt _ (by omega)
  by_cases hi : i = 0
  · subst hi
    simp [Array.getD, hp, Nat.mod_eq_of_lt hp]
  · by_cases hs : i < size + 1
    · have e1 := mod_cases (a := (head + buf.size - 1) % buf.size + i) (c := buf.size) (by omega)
      have e2 := mod_cases (a := head + (i - 1)) (c := buf.size) (by omega)
      have heq : ((head + buf.size - 1) % buf.size + i) % buf.size
          = (head + (i - 1)) % buf.size := by
        rw [e1, e2, e0]; repeat' split
        all_goals omega
      have hne : (head + buf.size - 1) % buf.size ≠ (head + (i - 1)) % buf.size := by
        rw [e2, e0]; repeat' split
        all_goals omega
      have hlt : (head + (i - 1)) % buf.size < buf.size := Nat.mod_lt _ (by omega)
      rw [heq]
      simp [hi, hs, show i - 1 < size by omega, Array.getD, hlt, hne]
    · simp [hi, hs, show ¬ i - 1 < size by omega]

/-- 先頭を取り出す: 返るのは 0 番目で、残りは 1 つ前へずれる。 -/
theorem popFront?_spec {q q' : Deque α} {x : α} (h : q.WF) (hp : q.popFront? = some (x, q')) :
    q.get? 0 = some x ∧ q'.WF ∧ q'.size + 1 = q.size ∧ ∀ i, q'.get? i = q.get? (i + 1) := by
  unfold popFront? at hp
  split at hp
  · simp at hp
  · rename_i y hy
    obtain ⟨buf, head, size⟩ := q
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hs : 0 < size := Nat.pos_of_ne_zero fun hc => by simp [get?, hc] at hy
    simp only [WF] at h
    refine ⟨hy, ⟨Nat.mod_lt _ (by omega), by simp only; omega⟩,
      by simp only; omega, fun i => ?_⟩
    simp only [get?, Nat.mod_add_mod, show head + 1 + i = head + (i + 1) by omega,
      show (i < size - 1) = (i + 1 < size) by simp only [eq_iff_iff]; omega]

/-- 末尾を取り出す: 返るのは最後の要素で、残りの並びは変わらない。 -/
theorem popBack?_spec {q q' : Deque α} {x : α} (h : q.WF) (hp : q.popBack? = some (x, q')) :
    q.get? (q.size - 1) = some x ∧ q'.WF ∧ q'.size + 1 = q.size ∧
      ∀ i, i < q'.size → q'.get? i = q.get? i := by
  unfold popBack? at hp
  split at hp
  · simp at hp
  · rename_i y hy
    obtain ⟨buf, head, size⟩ := q
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hs : 0 < size := Nat.pos_of_ne_zero fun hc => by simp [get?, hc] at hy
    simp only [WF] at h
    refine ⟨hy, ⟨h.1, by simp only; omega⟩, by simp only; omega, fun i hi => ?_⟩
    simp only at hi
    simp [get?, hi, show i < size by omega]

end Cplib.Deque

namespace Cplib.Deque.Check

/-- 操作の列を、Deque とリストの両方で実行して、毎回の中身が一致するか調べる。 -/
def agree (ops : List Nat) : Bool := Id.run do
  let mut q : Deque Nat := .empty
  let mut l : List Nat := []
  for op in ops do
    match op % 5 with
    | 0 => q := q.pushFront op; l := op :: l
    | 1 =>
      let r := q.popFront?
      if r.map (·.1) != l.head? then return false
      if let some (_, q') := r then q := q'
      l := l.tail
    | 2 =>
      let r := q.popBack?
      if r.map (·.1) != l.getLast? then return false
      if let some (_, q') := r then q := q'
      l := l.dropLast
    | _ => q := q.pushBack op; l := l ++ [op]
    if q.toArray.toList != l || q.size != l.length || q.isEmpty != l.isEmpty then return false
  return true

-- 擬似乱数の操作列 20 本（各 80 回）で、リストと一致。
#guard (List.range 20).all fun s =>
  agree ((List.range 80).map fun i => (i * i * 31 + i * (s * 17 + 7) + s) % 1009 / 3)

#guard (Deque.ofArray (Array.range 20)).toArray == Array.range 20
#guard ((Deque.empty : Deque Nat).popFront?.isNone && (Deque.empty : Deque Nat).popBack?.isNone)

end Cplib.Deque.Check
