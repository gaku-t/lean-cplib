-- @snippet deque: 両端キュー（リングバッファ、Lean本体のみ）
/-!
両端キュー。Python の `collections.deque` にあたる。

- `empty`             : 空のキュー
- `ofArray a`         : 配列から作る（先頭が a[0]）            O(n)
- `pushBack x`        : 末尾に追加（append）                   ならし O(1)
- `pushFront x`       : 先頭に追加（appendleft）               ならし O(1)
- `popFront?`         : 先頭を取り出す（popleft）。空なら none O(1)
- `popBack?`          : 末尾を取り出す（pop）。空なら none     O(1)
- `get? i`            : 先頭から i 番目（0 始まり）            O(1)
- `size`, `isEmpty`                                            O(1)
- `toArray`           : 先頭から順に並べた配列                 O(n)

使い方:
  let mut q : Cplib.Deque Nat := .empty
  q := q.pushBack 0
  while true do
    let some (x, q') := q.popFront? | break
    q := q'
    ...

`q := q'` を忘れると、同じ要素を取り出し続ける。
取り出したあとに前の q も使い続けると、次の追加で中の配列がコピーされて遅くなる。
-/
namespace Cplib

structure Deque (α : Type) where
  /-- 輪のように使う入れ物。先頭から i 番目は buf[(head + i) % buf.size]。 -/
  buf : Array (Option α) := Array.replicate 8 none
  head : Nat := 0
  /-- 要素数。 -/
  size : Nat := 0

namespace Deque

variable {α : Type}

/-- 空のキュー。 -/
def empty : Deque α := {}

/-- 空かどうか。 -/
@[inline] def isEmpty (q : Deque α) : Bool := q.size == 0

/-- 先頭から i 番目（0 始まり）。範囲外なら none。 -/
def get? (q : Deque α) (i : Nat) : Option α :=
  if i < q.size then q.buf.getD ((q.head + i) % q.buf.size) none else none

/-- いっぱいなら、入れ物を約 2 倍にする。 -/
def reserve (q : Deque α) : Deque α :=
  if q.size < q.buf.size then q
  else
    { buf := Array.ofFn (n := 2 * q.buf.size + 1) fun i => q.get? i
      head := 0
      size := q.size }

/-- 末尾に追加。 -/
def pushBack (q : Deque α) (x : α) : Deque α :=
  let ⟨buf, head, size⟩ := q.reserve
  let i := (head + size) % buf.size
  ⟨buf.setIfInBounds i (some x), head, size + 1⟩

/-- 先頭に追加。 -/
def pushFront (q : Deque α) (x : α) : Deque α :=
  let ⟨buf, head, size⟩ := q.reserve
  let i := (head + buf.size - 1) % buf.size
  ⟨buf.setIfInBounds i (some x), i, size + 1⟩

/-- 先頭と、それを除いた残り。空なら none。 -/
def popFront? (q : Deque α) : Option (α × Deque α) :=
  match q.get? 0 with
  | none => none
  | some x =>
    let ⟨buf, head, size⟩ := q
    let i := (head + 1) % buf.size
    some (x, ⟨buf, i, size - 1⟩)

/-- 末尾と、それを除いた残り。空なら none。 -/
def popBack? (q : Deque α) : Option (α × Deque α) :=
  match q.get? (q.size - 1) with
  | none => none
  | some x =>
    let ⟨buf, head, size⟩ := q
    some (x, ⟨buf, head, size - 1⟩)

/-- 配列から作る。 -/
def ofArray (a : Array α) : Deque α := a.foldl pushBack empty

/-- 先頭から順に並べた配列。 -/
def toArray (q : Deque α) : Array α := (Array.range q.size).filterMap q.get?

end Deque

end Cplib
