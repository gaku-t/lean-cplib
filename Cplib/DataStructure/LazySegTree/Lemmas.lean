import Cplib.DataStructure.LazySegTree.Basic
/-!
遅延セグメント木の性質（提出には使わない）。

空の区間の証明と、素朴な計算との突き合わせ。
積が正しいことの一般の証明はこれから足す。
-/
namespace Cplib.LazySegTree

variable {S F : Type}

/-- 空の区間の積は e。 -/
theorem prod_of_le (st : LazySegTree S F) {l r : Nat} (h : r ≤ l) : st.prod l r = st.ops.e := by
  have : min r st.n ≤ l := by omega
  simp [prod, this]

/-- 空の区間への作用は何もしない。 -/
theorem apply_of_le (st : LazySegTree S F) {l r : Nat} (f : F) (h : r ≤ l) :
    st.apply l r f = st := by
  have : min r st.n ≤ l := by omega
  simp [apply, this]

end Cplib.LazySegTree

/-! ## 計算の確認（`#guard` はビルド時に実行され、偽ならエラー） -/

namespace Cplib.LazySegTree.Check

/-- 区間アフィン変換 x ↦ b * x + c と区間和（値は (和, 長さ)）。作用は可換でない。 -/
def ops : LazyOps (Int × Int) (Int × Int) :=
  { op := fun x y => (x.1 + y.1, x.2 + y.2)
    e := (0, 0)
    mapping := fun f x => (f.1 * x.1 + f.2 * x.2, x.2)
    comp := fun f g => (f.1 * g.1, f.1 * g.2 + f.2) }

def naiveSum (a : Array Int) (l r : Nat) : Int := (a.extract l r).foldl (· + ·) 0

-- n = 1 … 9 で、作用・1点更新を混ぜて行い、そのつど全部の区間の和が素朴な計算と一致。
#guard (List.range 10).all fun n => Id.run do
  let mut a : Array Int := (Array.range n).map fun (i : Nat) => (i : Int) + 1
  let mut st := LazySegTree.ofArray ops (a.map fun x => (x, 1))
  let mut ok := true
  for t in [0:30] do
    let l := t * 7 % (n + 1)
    let r := t * 5 % (n + 1)
    let b : Int := (t % 3 : Nat) - 1
    let c : Int := t
    if t % 4 = 3 then
      a := a.setIfInBounds l c
      st := st.set l (c, 1)
    else
      a := a.mapIdx fun i x => if l ≤ i ∧ i < r then b * x + c else x
      st := st.apply l r (b, c)
    for l in [0:n+1] do
      for r in [0:n+1] do
        if (st.prod l r).1 != naiveSum a l r then ok := false
    if st.allProd.1 != naiveSum a 0 n then ok := false
  return ok

end Cplib.LazySegTree.Check
