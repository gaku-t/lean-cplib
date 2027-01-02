-- @snippet subsets: 部分集合・組み合わせの列挙（Lean本体のみ）
/-!
配列の部分集合の列挙（Python の itertools.combinations と powerset）。
受け取るのも返すのも Array なので、添字で読んでも遅くならない。

- `combinations k a` : a から k 個選ぶ方法を、前の要素から順に並べる
- `powerset a`       : 全部の部分集合を、要素数の少ない順に並べる（2^n 個）

使い方:
  for s in Cplib.combinations 2 #[1, 2, 3] do   -- #[1, 2], #[1, 3], #[2, 3]
    ...

全部をメモリに作るので、n が 20 に近いときは次のビット全探索のほうが速い:
  for bit in [0:2 ^ n] do
    for i in [0:n] do
      if bit.testBit i then ...
-/
namespace Cplib

variable {α : Type}

/-- xs から k 個選ぶ方法の一覧（List 版。combinations の中身）。 -/
def combinationsList : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (combinationsList k xs).map (x :: ·) ++ combinationsList (k + 1) xs

/-- a から k 個選ぶ方法の一覧。 -/
def combinations (k : Nat) (a : Array α) : Array (Array α) :=
  ((combinationsList k a.toList).map List.toArray).toArray

/-- 全部の部分集合を、要素数の少ない順に並べる。 -/
def powerset (a : Array α) : Array (Array α) :=
  (Array.range (a.size + 1)).flatMap fun k => combinations k a

end Cplib
