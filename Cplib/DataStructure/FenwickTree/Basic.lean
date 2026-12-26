-- @snippet fenwick: Fenwick木（点加算・区間和、Lean本体のみ）
/-!
Fenwick 木（Binary Indexed Tree）。添字は 0 始まり。

- `add i x`     : a[i] += x            O(log n)
- `prefixSum r` : a[0] + … + a[r-1]    O(log n)
- `sum l r`     : a[l] + … + a[r-1]    O(log n)（引き算 `Sub` が要る）

要素の型は `Add` と `Zero` があれば何でもよい（`prefixSum` は足し算が可換・結合的なら正しい）。
例: `Nat`, `Int`, 自作の modint。

使い方:
  let mut ft := Cplib.FenwickTree.create (α := Nat) n
  ft := ft.add i x
  IO.println (ft.sum l r)

配列が他から参照されていなければ、Lean は配列をその場で書き換えるので、
`let mut ft` に入れ直して使えば速い。
-/
namespace Cplib

structure FenwickTree (α : Type) where
  /-- 内部の配列。data[j-1] が 1 始まりの位置 j の区間和を持つ。 -/
  data : Array α

namespace FenwickTree

variable {α : Type}

/-- j の最下位ビット（j > 0 のとき）。 -/
@[inline] def lowbit (j : Nat) : Nat := j &&& (j ^^^ (j - 1))

/-- 要素数 n、全部 0 の状態を作る。 -/
def create [Zero α] (n : Nat) : FenwickTree α := ⟨Array.replicate n 0⟩

/-- 要素数。 -/
def size (ft : FenwickTree α) : Nat := ft.data.size

/-- 1 始まりの位置 j から上へ x を足していく（fuel 回まで）。 -/
def addAux [Add α] (x : α) : Nat → Array α → Nat → Array α
  | 0, d, _ => d
  | fuel + 1, d, j =>
    if j = 0 ∨ d.size < j then d
    else addAux x fuel (d.modify (j - 1) (· + x)) (j + lowbit j)

/-- a[i] に x を足す。範囲外の i は何もしない。 -/
def add [Add α] (ft : FenwickTree α) (i : Nat) (x : α) : FenwickTree α :=
  let ⟨d⟩ := ft
  ⟨addAux x (d.size + 1) d (i + 1)⟩

/-- 1 始まりの位置 j から下へ和をとる（fuel 回まで）。 -/
def prefixAux [Add α] [Zero α] (d : Array α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | fuel + 1, j, acc =>
    if j = 0 then acc
    else prefixAux d fuel (j - lowbit j) (acc + d.getD (j - 1) 0)

/-- a[0] + … + a[r-1]。r が要素数を超えたら全体の和。 -/
def prefixSum [Add α] [Zero α] (ft : FenwickTree α) (r : Nat) : α :=
  let r := min r ft.data.size
  prefixAux ft.data r r 0

/-- a[l] + … + a[r-1]。 -/
def sum [Add α] [Sub α] [Zero α] (ft : FenwickTree α) (l r : Nat) : α :=
  ft.prefixSum r - ft.prefixSum l

/-- 配列から作るときの下請け。位置 j の値を親 j + lowbit j に足していく。 -/
def ofArrayAux [Add α] [Zero α] : Nat → Array α → Nat → Array α
  | 0, d, _ => d
  | fuel + 1, d, j =>
    let k := j + lowbit j
    let v := d.getD (j - 1) 0
    let d := if k ≤ d.size then d.modify (k - 1) (· + v) else d
    ofArrayAux fuel d (j + 1)

/-- 配列から作る。O(n)。 -/
def ofArray [Add α] [Zero α] (a : Array α) : FenwickTree α :=
  ⟨ofArrayAux a.size a 1⟩

end FenwickTree

end Cplib
