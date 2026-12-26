-- @snippet permutations: 順列の列挙・次の順列（Lean本体のみ）
/-!
順列の列挙。

- `permutations xs`    : 全部の並べ方（Python の itertools.permutations と同じ順。xs が昇順なら辞書順）
- `permutationsK k xs` : k 個を選んで並べる方法（permutations(xs, k)）
- `nextPermutation a`  : 辞書順で次の並び（C++ の next_permutation）。最後の並びなら none

使い方:
  for p in Cplib.permutations (List.range n) do
    ...

全部をメモリに作るので、n は 9 くらいまで。それより大きいときや、同じ値が混ざって
いて重複を除きたいときは nextPermutation で 1 つずつ進める:
  let mut cur := some #[1, 1, 2]     -- 昇順から始める
  while true do
    let some p := cur | break
    ...
    cur := Cplib.nextPermutation p
-/
namespace Cplib

variable {α : Type}

/-- 1 個選ぶ方法を、(選んだもの, 残り) で並べる。 -/
def selects : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (selects xs).map fun (y, rest) => (y, x :: rest)

/-- k 個を選んで並べる方法。 -/
def permutationsK : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, xs => (selects xs).flatMap fun (x, rest) => (permutationsK k rest).map (x :: ·)

/-- 全部の並べ方。 -/
def permutations (xs : List α) : List (List α) := permutationsK xs.length xs

/-- 辞書順で次の並び。最後の並び（降順）なら none。 -/
def nextPermutation [LT α] [DecidableLT α] [Inhabited α] (a : Array α) : Option (Array α) :=
  Id.run do
    let n := a.size
    -- a[i] < a[i+1] となる最も右の i
    let mut i := n
    for t in [2:n+1] do
      if a[n - t]! < a[n - t + 1]! then
        i := n - t
        break
    if i = n then return none
    -- a[i] < a[j] となる最も右の j
    let mut j := i + 1
    for t in [1:n-i] do
      if a[i]! < a[n - t]! then
        j := n - t
        break
    let b := a.swapIfInBounds i j
    return some (b.extract 0 (i + 1) ++ (b.extract (i + 1) n).reverse)

end Cplib
