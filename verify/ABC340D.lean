import Cplib.Idiom.Core.Input
import Cplib.Graph.Dijkstra.Basic
/-!
ABC340 D - Super Takahashi Bros.
https://atcoder.jp/contests/abc340/tasks/abc340_d

ステージ i から i + 1 へ重み A、X へ重み B の有向辺を張った最短距離。

提出用の1ファイルは `scripts/bundle verify/ABC340D.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let mut edges := #[]
  for i in [0:n-1] do
    let a ← sc.nat
    let b ← sc.nat
    let x ← sc.nat
    edges := (edges.push (i, i + 1, a)).push (i, x - 1, b)
  let dist := dijkstra (adjListW n edges (directed := true)) 0
  IO.println ((dist.getD (n - 1) none).getD 0)
