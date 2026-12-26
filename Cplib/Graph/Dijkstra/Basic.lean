import Cplib.DataStructure.Heap.Basic
-- @snippet dijkstra: ダイクストラ法（重みつき最短距離、Lean本体のみ）
/-!
ダイクストラ法。頂点は 0 … n-1、隣接リストは (行き先, 重み) の配列。
重みは自然数（負の辺は扱えない）。

- `adjListW n edges (directed := false)` : 辺 (u, v, 重み) の配列から隣接リストを作る O(n + m)
- `dijkstra g s` : 始点 s からの最短距離（届かない頂点は none）             O((n + m) log m)

使い方:
  let g := Cplib.adjListW n edges       -- edges : Array (Nat × Nat × Nat)、0 始まり
  let dist := Cplib.dijkstra g 0
-/
namespace Cplib

/-- 辺 (u, v, 重み) の配列から隣接リストを作る。 -/
def adjListW (n : Nat) (edges : Array (Nat × Nat × Nat)) (directed : Bool := false) :
    Array (Array (Nat × Nat)) := Id.run do
  let mut g : Array (Array (Nat × Nat)) := Array.replicate n #[]
  for (u, v, w) in edges do
    g := g.modify u (·.push (v, w))
    if !directed then g := g.modify v (·.push (u, w))
  return g

/-- 始点 s からの最短距離。届かない頂点は none。 -/
def dijkstra (g : Array (Array (Nat × Nat))) (s : Nat) : Array (Option Nat) := Id.run do
  let mut dist : Array (Option Nat) := (Array.replicate g.size none).setIfInBounds s (some 0)
  let mut h : Heap (Nat × Nat) := (Heap.empty fun x y => x.1 < y.1).push (0, s)
  -- ヒープに入るのは始点と各辺で高々 1 回なので、この回数で必ず空になる
  for _ in [0:g.foldl (fun c a => c + a.size) 1] do
    let some (d, u) := h.top? | break
    h := h.pop
    if dist.getD u none == some d then
      for (v, w) in g.getD u #[] do
        let nd := d + w
        let better : Bool := match dist.getD v (some 0) with
          | some old => decide (nd < old)
          | none => true
        if better then
          dist := dist.setIfInBounds v (some nd)
          h := h.push (nd, v)
  return dist

end Cplib
