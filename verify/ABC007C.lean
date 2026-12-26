import Cplib.Idiom.Core.Input
import Cplib.Graph.Search.Basic
/-!
ABC007 C - 幅優先探索
https://atcoder.jp/contests/abc007/tasks/abc007_3

マス (i, j) を頂点 i * c + j とし、隣り合う空きマスを辺で結んで BFS をする。

提出用の1ファイルは `scripts/bundle verify/ABC007C.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let r ← sc.nat
  let c ← sc.nat
  let sy ← sc.nat
  let sx ← sc.nat
  let gy ← sc.nat
  let gx ← sc.nat
  let grid := (← sc.strs r).map fun s => s.toList.toArray
  let free := fun i j => (grid.getD i #[]).getD j '#' == '.'
  let mut edges := #[]
  for i in [0:r] do
    for j in [0:c] do
      if free i j then
        if free (i + 1) j then edges := edges.push (i * c + j, (i + 1) * c + j)
        if free i (j + 1) then edges := edges.push (i * c + j, i * c + j + 1)
  let dist := bfs (adjList (r * c) edges) ((sy - 1) * c + (sx - 1))
  IO.println ((dist.getD ((gy - 1) * c + (gx - 1)) none).getD 0)
