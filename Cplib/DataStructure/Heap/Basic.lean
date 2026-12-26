-- @snippet heap: 優先度付きキュー（二分ヒープ、Lean本体のみ）
/-!
優先度付きキュー。`lt x y` が true の x を先に取り出す。

- `empty lt`       : 空のヒープ。lt が `(· < ·)` なら小さい順、`(· > ·)` なら大きい順
- `ofArray lt a`   : 配列から作る                         O(n log n)
- `push x`         : 追加                                 O(log n)
- `top?`           : 先頭（取り出さない。空なら none）    O(1)
- `pop`            : 先頭を捨てる（空なら何もしない）     O(log n)
- `size`, `isEmpty`

使い方:
  let mut h : Cplib.Heap Nat := Cplib.Heap.empty (· < ·)
  h := h.push 3
  while true do
    let some x := h.top? | break
    h := h.pop
    ...
組 (Nat × Nat) を 1 つ目で比べるなら `Heap.empty (fun x y => x.1 < y.1)`。

取り出しを `top?` と `pop` に分けているのは、(値, 残り) を一度に返す形だと、
書き方によって元のヒープが残り、毎回配列がコピーされて遅くなるため。
-/
namespace Cplib

structure Heap (α : Type) where
  lt : α → α → Bool
  /-- data[0] が先頭。i の子は 2i+1 と 2i+2。 -/
  data : Array α

namespace Heap

variable {α : Type}

/-- 空のヒープ。 -/
def empty (lt : α → α → Bool) : Heap α := ⟨lt, #[]⟩

/-- 要素数。 -/
@[inline] def size (h : Heap α) : Nat := h.data.size

/-- 空かどうか。 -/
@[inline] def isEmpty (h : Heap α) : Bool := h.data.isEmpty

/-- 先頭。取り出さない。 -/
@[inline] def top? (h : Heap α) : Option α := h.data[0]?

/-- 位置 i の要素を、親より先に出るべき間だけ上げる（fuel 回まで）。 -/
def siftUp (lt : α → α → Bool) : Nat → Array α → Nat → Array α
  | 0, d, _ => d
  | fuel + 1, d, i =>
    let p := (i - 1) / 2
    if h : i < d.size ∧ p < d.size then
      if lt d[i] d[p] then siftUp lt fuel (d.swap i p h.1 h.2) p else d
    else d

/-- 位置 i の要素を、子のほうが先に出るべき間だけ下げる（fuel 回まで）。 -/
def siftDown (lt : α → α → Bool) : Nat → Array α → Nat → Array α
  | 0, d, _ => d
  | fuel + 1, d, i =>
    let l := 2 * i + 1
    if hl : l < d.size then
      let c := if hr : l + 1 < d.size then (if lt d[l + 1] d[l] then l + 1 else l) else l
      if h : c < d.size ∧ i < d.size then
        if lt d[c] d[i] then siftDown lt fuel (d.swap i c h.2 h.1) c else d
      else d
    else d

/-- 追加。 -/
def push (h : Heap α) (x : α) : Heap α :=
  let ⟨lt, d⟩ := h
  let i := d.size
  ⟨lt, siftUp lt i (d.push x) i⟩

/-- 先頭を捨てる。空なら何もしない。 -/
def pop (h : Heap α) : Heap α :=
  let ⟨lt, d⟩ := h
  let d := (d.swapIfInBounds 0 (d.size - 1)).pop
  ⟨lt, siftDown lt d.size d 0⟩

/-- 配列から作る。 -/
def ofArray (lt : α → α → Bool) (a : Array α) : Heap α := a.foldl push (empty lt)

end Heap

end Cplib
