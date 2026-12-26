-- @snippet cumsum: 累積和（1次元・2次元、Lean本体のみ）
/-!
累積和。区間は半開区間 [l, r)、添字は 0 始まり。

- `CumSum.ofArray a`      : 1次元の累積和を作る                             O(n)
- `c.sum l r`             : a[l] + … + a[r-1]（l ≤ r ≤ n）                O(1)
- `CumSum2D.ofArray a`    : 2次元の累積和を作る（a は行の配列、各行は同じ長さ）O(h * w)
- `c.sum r1 c1 r2 c2`     : 行 [r1, r2)、列 [c1, c2) の和                   O(1)

使い方:
  let c := Cplib.CumSum.ofArray a
  IO.println (c.sum l r)

引き算をするので、負の数が混ざるときは `Int` か modint で使う（Nat は 0 以上なら正しい）。
範囲外の添字は PANIC を出す。
-/
namespace Cplib

structure CumSum (α : Type) where
  /-- acc[i] = a[0] + … + a[i-1] -/
  acc : Array α

/-- 1次元の累積和を作る。 -/
def CumSum.ofArray {α : Type} [Add α] [Zero α] (a : Array α) : CumSum α := Id.run do
  let mut acc := Array.emptyWithCapacity (a.size + 1)
  let mut s : α := 0
  acc := acc.push s
  for x in a do
    s := s + x
    acc := acc.push s
  return ⟨acc⟩

/-- a[l] + … + a[r-1]。 -/
@[inline] def CumSum.sum {α : Type} [Sub α] [Inhabited α] (c : CumSum α) (l r : Nat) : α :=
  c.acc[r]! - c.acc[l]!

structure CumSum2D (α : Type) where
  /-- acc[i][j] = 行 [0, i)、列 [0, j) の和 -/
  acc : Array (Array α)

/-- 2次元の累積和を作る。 -/
def CumSum2D.ofArray {α : Type} [Add α] [Zero α] [Inhabited α] (a : Array (Array α)) :
    CumSum2D α := Id.run do
  let w := (a.getD 0 #[]).size
  let mut prev : Array α := Array.replicate (w + 1) 0
  let mut acc := #[prev]
  for row in a do
    let mut cur := Array.emptyWithCapacity (w + 1)
    let mut s : α := 0
    cur := cur.push s
    for j in [0:w] do
      s := s + row[j]!
      cur := cur.push (prev[j + 1]! + s)
    acc := acc.push cur
    prev := cur
  return ⟨acc⟩

/-- 行 [r1, r2)、列 [c1, c2) の和。 -/
@[inline] def CumSum2D.sum {α : Type} [Add α] [Sub α] [Inhabited α] (c : CumSum2D α)
    (r1 c1 r2 c2 : Nat) : α :=
  (c.acc[r2]![c2]! + c.acc[r1]![c1]!) - (c.acc[r1]![c2]! + c.acc[r2]![c1]!)

end Cplib
