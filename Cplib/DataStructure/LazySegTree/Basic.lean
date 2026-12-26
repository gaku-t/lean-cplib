-- @snippet lazysegtree: 遅延セグメント木（区間作用・区間積、Lean本体のみ）
/-!
遅延セグメント木。添字は 0 始まり、区間は半開区間 [l, r)。
S は値、F は作用（区間に一度にかける操作）の型。

- `ofArray ops a`   : 配列から作る                                  O(n)
- `apply l r f`     : a[l] … a[r-1] に f を作用させる               O(log n)
- `prod l r`        : a[l] op … op a[r-1]（空なら e）              O(log n)
- `set i x`         : a[i] := x（範囲外は何もしない）               O(log n)
- `get i`           : a[i]                                          O(log n)
- `allProd`         : 全体の積                                      O(1)

`ops` に渡すもの（ACL と同じ約束。ただし恒等作用 id は要らない）:
- `op`, `e`       : 値の結合的な演算と単位元
- `mapping f x`   : 作用 f を値 x にかける。mapping f (op x y) = op (mapping f x) (mapping f y)
- `comp f g`      : g のあとに f をかける作用
区間和に加算するときなど、長さが要る場合は S に (和, 長さ) を持たせる。

使い方（区間加算・区間最大値）:
  let ops : Cplib.LazyOps Int Int :=
    { op := max, e := -10^18, mapping := (· + ·), comp := (· + ·) }
  let mut st := Cplib.LazySegTree.ofArray ops a
  st := st.apply l r 5
  IO.println (st.prod l r)     -- prod と get は木を書き換えない
-/
namespace Cplib

structure LazyOps (S F : Type) where
  op : S → S → S
  e : S
  mapping : F → S → S
  comp : F → F → F

structure LazySegTree (S F : Type) where
  ops : LazyOps S F
  /-- 要素数。 -/
  n : Nat
  /-- 葉の数（n 以上の 2 のべき）。 -/
  size : Nat
  /-- data[1] が根、data[size + i] が葉。自分への作用はかけ終わった値。 -/
  data : Array S
  /-- 節の作用のうち、子にまだ伝えていないもの（なければ none）。 -/
  lz : Array (Option F)

namespace LazySegTree

variable {S F : Type}

/-- 配列から作る。 -/
def ofArray (ops : LazyOps S F) (a : Array S) : LazySegTree S F := Id.run do
  let n := a.size
  let size := if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1)
  let mut data := Array.replicate size ops.e ++ a ++ Array.replicate (size - n) ops.e
  for j in [1:size] do
    let i := size - j
    data := data.setIfInBounds i
      (ops.op (data.getD (2 * i) ops.e) (data.getD (2 * i + 1) ops.e))
  return { ops, n, size, data, lz := Array.replicate size none }

/-- 節 k 全体に f をかける。 -/
@[inline] def applyNode (st : LazySegTree S F) (k : Nat) (f : F) : LazySegTree S F :=
  let ⟨ops, n, size, d, lz⟩ := st
  let v := ops.mapping f (d.getD k ops.e)
  if k < size then
    let g := match lz.getD k none with
      | some g => ops.comp f g
      | none => f
    ⟨ops, n, size, d.setIfInBounds k v, lz.setIfInBounds k (some g)⟩
  else ⟨ops, n, size, d.setIfInBounds k v, lz⟩

/-- 節 k にたまった作用を子に伝える。 -/
def push (st : LazySegTree S F) (k : Nat) : LazySegTree S F :=
  let ⟨ops, n, size, d, lz⟩ := st
  match lz.getD k none with
  | none => ⟨ops, n, size, d, lz⟩
  | some f =>
    let st : LazySegTree S F := ⟨ops, n, size, d, lz.setIfInBounds k none⟩
    (st.applyNode (2 * k) f).applyNode (2 * k + 1) f

/-- 節 k の値を子から計算し直す。 -/
def pull (st : LazySegTree S F) (k : Nat) : LazySegTree S F :=
  let ⟨ops, n, size, d, lz⟩ := st
  let v := ops.op (d.getD (2 * k) ops.e) (d.getD (2 * k + 1) ops.e)
  ⟨ops, n, size, d.setIfInBounds k v, lz⟩

/-- 節 k（区間 [a, a + w)）の中で、[l, r) に f をかける。 -/
def applyAux (l r : Nat) (f : F) : Nat → LazySegTree S F → Nat → Nat → Nat → LazySegTree S F
  | 0, st, _, _, _ => st
  | fuel + 1, st, k, a, w =>
    if r ≤ a ∨ a + w ≤ l then st
    else if l ≤ a ∧ a + w ≤ r then st.applyNode k f
    else
      let h := w / 2
      let st := st.push k
      let st := applyAux l r f fuel st (2 * k) a h
      let st := applyAux l r f fuel st (2 * k + 1) (a + h) h
      st.pull k

/-- a[l] … a[r-1] に f を作用させる。r が要素数を超えたら最後まで。 -/
def apply (st : LazySegTree S F) (l r : Nat) (f : F) : LazySegTree S F :=
  let r := min r st.n
  if r ≤ l then st
  else
    let size := st.size
    applyAux l r f (size.log2 + 1) st 1 0 size

/-- 節 k（区間 [a, a + w)）の中の、[l, r) の積。木は書き換えない。 -/
def prodAux (st : LazySegTree S F) (l r : Nat) : Nat → Nat → Nat → Nat → S
  | 0, _, _, _ => st.ops.e
  | fuel + 1, k, a, w =>
    if r ≤ a ∨ a + w ≤ l then st.ops.e
    else if l ≤ a ∧ a + w ≤ r then st.data.getD k st.ops.e
    else
      let h := w / 2
      let m := a + h
      -- 片側だけのときは単位元との演算を省く
      let v :=
        if r ≤ m then prodAux st l r fuel (2 * k) a h
        else if m ≤ l then prodAux st l r fuel (2 * k + 1) m h
        else st.ops.op (prodAux st l r fuel (2 * k) a h) (prodAux st l r fuel (2 * k + 1) m h)
      match st.lz.getD k none with
      | some f => st.ops.mapping f v
      | none => v

/-- a[l] op … op a[r-1]。r が要素数を超えたら最後まで。空の区間なら e。 -/
def prod (st : LazySegTree S F) (l r : Nat) : S :=
  let r := min r st.n
  if r ≤ l then st.ops.e else prodAux st l r (st.size.log2 + 1) 1 0 st.size

/-- 全体の積。 -/
def allProd (st : LazySegTree S F) : S := st.data.getD 1 st.ops.e

/-- a[i]。範囲外なら e。 -/
def get (st : LazySegTree S F) (i : Nat) : S := st.prod i (i + 1)

/-- 節 k（幅 w）の中の i 番目を x にする。 -/
def setAux (x : S) : Nat → LazySegTree S F → Nat → Nat → Nat → LazySegTree S F
  | 0, st, k, _, _ =>
    let ⟨ops, n, size, d, lz⟩ := st
    ⟨ops, n, size, d.setIfInBounds k x, lz⟩
  | fuel + 1, st, k, i, w =>
    let h := w / 2
    let st := st.push k
    let st := if i < h then setAux x fuel st (2 * k) i h
      else setAux x fuel st (2 * k + 1) (i - h) h
    st.pull k

/-- a[i] := x。範囲外の i は何もしない。 -/
def set (st : LazySegTree S F) (i : Nat) (x : S) : LazySegTree S F :=
  if i < st.n then
    let size := st.size
    setAux x size.log2 st 1 i size
  else st

end LazySegTree

end Cplib
