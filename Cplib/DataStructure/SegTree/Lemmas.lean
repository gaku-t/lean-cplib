import Cplib.DataStructure.SegTree.Basic
/-!
セグメント木の性質（提出には使わない）。

空の区間の積が e になることの証明と、素朴な計算との突き合わせ。
積が正しいことの一般の証明はこれから足す。
-/
namespace Cplib.SegTree

variable {α : Type}

/-- 空の区間の積は e。 -/
theorem prod_of_le (st : SegTree α) {l r : Nat} (h : r ≤ l) : st.prod l r = st.e := by
  have : min r st.n ≤ l := by omega
  simp [prod, this]

/-- 1点更新で要素数は変わらない。 -/
theorem n_set (st : SegTree α) (i : Nat) (x : α) : (st.set i x).n = st.n := by
  obtain ⟨op, e, n, size, d⟩ := st
  simp only [set]
  split <;> rfl

end Cplib.SegTree

/-! ## 計算の確認（`#guard` はビルド時に実行され、偽ならエラー） -/

namespace Cplib.SegTree.Check

/-- 演算の順番の誤りも見つかるように、可換でない文字列の連結を使う。 -/
def strs (n : Nat) : Array String := (Array.range n).map fun i => s!"{i},"

def naive (a : Array String) (l r : Nat) : String :=
  (a.extract l r).foldl (· ++ ·) ""

-- n = 0 … 17 の全部の区間で、積が素朴な計算と一致。
#guard (List.range 18).all fun n =>
  let a := strs n
  let st := SegTree.ofArray (· ++ ·) "" a
  st.allProd == naive a 0 n &&
    (List.range (n + 1)).all fun l => (List.range (n + 1)).all fun r =>
      st.prod l r == naive a l r

-- どの1点を更新しても一致。
#guard (List.range 10).all fun n => (List.range n).all fun i =>
  let a := (strs n).setIfInBounds i "x"
  let st := (SegTree.ofArray (· ++ ·) "" (strs n)).set i "x"
  st.get i == "x" && (List.range (n + 1)).all fun l => (List.range (n + 1)).all fun r =>
    st.prod l r == naive a l r

-- maxRight / minLeft（全要素 1 の和が c 以下という条件で、答えは l + c / r - c）。
#guard (List.range 18).all fun n =>
  let st := SegTree.ofArray (· + ·) 0 (Array.replicate n 1)
  (List.range (n + 1)).all fun i => (List.range 20).all fun c =>
    st.maxRight i (· ≤ c) == min n (i + c) && st.minLeft i (· ≤ c) == i - c

end Cplib.SegTree.Check
