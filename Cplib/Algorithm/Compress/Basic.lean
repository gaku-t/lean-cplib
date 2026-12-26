import Cplib.Algorithm.Bisect.Basic
-- @snippet compress: 座標圧縮・整列（Lean本体のみ）
/-!
座標圧縮。大小関係を保ったまま、値を 0, 1, 2, … に置き換える。

- `sortArr a`   : 昇順に整列（マージソート）                       O(n log n)
- `dedup a`     : 整列済みの配列から、同じ値を1つにまとめる         O(n)
- `compress a`  : (ranks, vals) を返す。ranks[i] は a[i] が小さいほうから何種類目か（0 始まり）、
                  vals[ranks[i]] = a[i]                              O(n log n)

使い方:
  let (ranks, vals) := Cplib.compress #[30, 10, 30, 20]
  -- ranks = #[2, 0, 2, 1]、vals = #[10, 20, 30]
-/
namespace Cplib

variable {α : Type} [LT α] [DecidableLT α]

/-- 昇順に整列する（安定、最悪でも O(n log n)）。 -/
def sortArr (a : Array α) : Array α :=
  (a.toList.mergeSort fun x y => !decide (y < x)).toArray

/-- 整列済みの配列から、同じ値を1つにまとめる。 -/
def dedup (a : Array α) : Array α :=
  a.foldl (init := #[]) fun acc x =>
    match acc.back? with
    | some y => if y < x then acc.push x else acc
    | none => acc.push x

/-- 座標圧縮。(各要素の順位, 順位ごとの値) を返す。 -/
def compress (a : Array α) : Array Nat × Array α :=
  let vals := dedup (sortArr a)
  (a.map fun x => bisectLeft vals x, vals)

end Cplib
