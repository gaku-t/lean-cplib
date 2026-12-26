-- @snippet segtree: セグメント木（1点更新・区間積、二分探索つき、Lean本体のみ）
/-!
セグメント木。添字は 0 始まり、区間は半開区間 [l, r)。

- `ofArray op e a`  : 配列から作る（op は結合的、e は単位元）      O(n)
- `create op e n`   : 要素数 n、全部 e で作る                       O(n)
- `set i x`         : a[i] := x（範囲外は何もしない）               O(log n)
- `get i`           : a[i]                                          O(1)
- `prod l r`        : a[l] op … op a[r-1]（空なら e）              O(log n)
- `allProd`         : 全体の積                                      O(1)
- `maxRight l p`    : p (prod l r) が成り立つ最大の r               O(log n)
- `minLeft r p`     : p (prod l r) が成り立つ最小の l               O(log n)
  （p e = true で、区間を伸ばすと true から false に一度だけ変わること）

使い方:
  let mut st := Cplib.SegTree.ofArray max 0 a   -- 区間最大値
  st := st.set i x
  IO.println (st.prod l r)
-/
namespace Cplib

structure SegTree (α : Type) where
  op : α → α → α
  e : α
  /-- 要素数。 -/
  n : Nat
  /-- 葉の数（n 以上の 2 のべき）。 -/
  size : Nat
  /-- data[1] が根、data[size + i] が a[i]。 -/
  data : Array α

namespace SegTree

variable {α : Type}

/-- 配列から作る。 -/
def ofArray (op : α → α → α) (e : α) (a : Array α) : SegTree α := Id.run do
  let n := a.size
  let size := if n ≤ 1 then 1 else 2 ^ ((n - 1).log2 + 1)
  let mut data := Array.replicate size e ++ a ++ Array.replicate (size - n) e
  for j in [1:size] do
    let i := size - j
    data := data.setIfInBounds i (op (data.getD (2 * i) e) (data.getD (2 * i + 1) e))
  return { op, e, n, size, data }

/-- 要素数 n、全部 e で作る。 -/
def create (op : α → α → α) (e : α) (n : Nat) : SegTree α :=
  ofArray op e (Array.replicate n e)

/-- 位置 i の先祖を、下から順に計算し直す（fuel 回まで）。 -/
def updateAux (op : α → α → α) (e : α) : Nat → Array α → Nat → Array α
  | 0, d, _ => d
  | fuel + 1, d, i =>
    if i ≤ 1 then d
    else
      let k := i / 2
      let v := op (d.getD (2 * k) e) (d.getD (2 * k + 1) e)
      updateAux op e fuel (d.setIfInBounds k v) k

/-- a[i] := x。範囲外の i は何もしない。 -/
def set (st : SegTree α) (i : Nat) (x : α) : SegTree α :=
  let ⟨op, e, n, size, d⟩ := st
  if i < n then
    ⟨op, e, n, size, updateAux op e (size + i) (d.setIfInBounds (size + i) x) (size + i)⟩
  else ⟨op, e, n, size, d⟩

/-- a[i]。範囲外なら e。 -/
def get (st : SegTree α) (i : Nat) : α :=
  if i < st.n then st.data.getD (st.size + i) st.e else st.e

/-- 左右から上へ積をとる（fuel 回まで）。 -/
def prodAux (op : α → α → α) (e : α) (d : Array α) : Nat → Nat → Nat → α → α → α
  | 0, _, _, sl, sr => op sl sr
  | fuel + 1, l, r, sl, sr =>
    if r ≤ l then op sl sr
    else
      let sl := if l % 2 = 1 then op sl (d.getD l e) else sl
      let sr := if r % 2 = 1 then op (d.getD (r - 1) e) sr else sr
      prodAux op e d fuel ((l + 1) / 2) (r / 2) sl sr

/-- a[l] op … op a[r-1]。r が要素数を超えたら最後まで。空の区間なら e。 -/
def prod (st : SegTree α) (l r : Nat) : α :=
  let r := min r st.n
  if r ≤ l then st.e
  else prodAux st.op st.e st.data (st.size + r) (st.size + l) (st.size + r) st.e st.e

/-- 全体の積。 -/
def allProd (st : SegTree α) : α := st.data.getD 1 st.e

/-- maxRight の下り：節 l の中で止まる位置を探す。 -/
def maxRightDown (st : SegTree α) (p : α → Bool) : Nat → Nat → α → Nat
  | 0, l, _ => l - st.size
  | fuel + 1, l, s =>
    if st.size ≤ l then l - st.size
    else
      let s' := st.op s (st.data.getD (2 * l) st.e)
      if p s' then maxRightDown st p fuel (2 * l + 1) s'
      else maxRightDown st p fuel (2 * l) s

/-- maxRight の上り：節 l を丸ごと足せる間、右へ進む。 -/
def maxRightUp (st : SegTree α) (p : α → Bool) : Nat → Nat → α → Nat
  | 0, _, _ => st.n
  | fuel + 1, l, s =>
    if l % 2 = 0 then maxRightUp st p fuel (l / 2) s
    else
      let s' := st.op s (st.data.getD l st.e)
      if p s' then
        -- l + 1 が 2 のべきなら右端まで来た
        if (l + 1) &&& l = 0 then st.n else maxRightUp st p fuel (l + 1) s'
      else maxRightDown st p st.size l s

/-- p (prod l r) が成り立つ最大の r（l ≤ r ≤ n）。 -/
def maxRight (st : SegTree α) (l : Nat) (p : α → Bool) : Nat :=
  if st.n ≤ l then st.n
  else maxRightUp st p (2 * (st.size + l) + 2) (st.size + l) st.e

/-- minLeft の下り：節 r の中で止まる位置を探す。 -/
def minLeftDown (st : SegTree α) (p : α → Bool) : Nat → Nat → α → Nat
  | 0, r, _ => r + 1 - st.size
  | fuel + 1, r, s =>
    if st.size ≤ r then r + 1 - st.size
    else
      let s' := st.op (st.data.getD (2 * r + 1) st.e) s
      if p s' then minLeftDown st p fuel (2 * r) s'
      else minLeftDown st p fuel (2 * r + 1) s

/-- minLeft の上り：r は「足す節の番号 + 1」。 -/
def minLeftUp (st : SegTree α) (p : α → Bool) : Nat → Nat → α → Nat
  | 0, _, _ => 0
  | fuel + 1, r, s =>
    -- r が 2 のべきなら左端まで来た
    if r &&& (r - 1) = 0 then
      let s' := st.op (st.data.getD 1 st.e) s
      if r = 2 * st.size then (if p s' then 0 else minLeftDown st p st.size 1 s) else 0
    else if r % 2 = 0 then minLeftUp st p fuel (r / 2) s
    else
      let s' := st.op (st.data.getD (r - 1) st.e) s
      if p s' then minLeftUp st p fuel (r - 1) s'
      else minLeftDown st p st.size (r - 1) s

/-- p (prod l r) が成り立つ最小の l（0 ≤ l ≤ r）。 -/
def minLeft (st : SegTree α) (r : Nat) (p : α → Bool) : Nat :=
  let r := min r st.n
  if r = 0 then 0
  else minLeftUp st p (2 * (st.size + r) + 2) (st.size + r) st.e

end SegTree

end Cplib
