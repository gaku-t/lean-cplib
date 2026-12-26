-- @snippet bisect: 二分探索（bisect_left / bisect_right、Lean本体のみ）
/-!
二分探索。Python の bisect と同じ向き。

- `firstTrue lo hi p` : lo ≤ i < hi で p i が true になる最小の i（なければ hi）。
                        p は false … false true … true の形であること    O(log (hi - lo))
- `bisectLeft a x`    : 昇順の a で、x 以上の最初の位置（= x 未満の個数） O(log n)
- `bisectRight a x`   : 昇順の a で、x より大きい最初の位置（= x 以下の個数）O(log n)

使い方:
  let i := Cplib.bisectLeft #[1, 3, 3, 5] 3     -- 1
  let j := Cplib.bisectRight #[1, 3, 3, 5] 3    -- 3
  let k := Cplib.firstTrue 0 1000 fun x => x * x ≥ 50   -- 答えで二分探索。8
-/
namespace Cplib

/-- lo ≤ i < hi で p i が true になる最小の i。なければ hi。 -/
def firstTrue (lo hi : Nat) (p : Nat → Bool) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if p mid then firstTrue lo mid p else firstTrue (mid + 1) hi p
  else hi
termination_by hi - lo

/-- 昇順の配列 a で、x 以上の最初の位置。 -/
def bisectLeft {α : Type} [LT α] [DecidableLT α] (a : Array α) (x : α) : Nat :=
  firstTrue 0 a.size fun i => if h : i < a.size then !decide (a[i] < x) else true

/-- 昇順の配列 a で、x より大きい最初の位置。 -/
def bisectRight {α : Type} [LT α] [DecidableLT α] (a : Array α) (x : α) : Nat :=
  firstTrue 0 a.size fun i => if h : i < a.size then decide (x < a[i]) else true

end Cplib
