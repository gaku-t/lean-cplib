import Cplib.Idiom.Core.Input
import Cplib.Graph.Search.Basic
import Cplib.Idiom.Core.Output
/-!
ABC138 D - Ki
https://atcoder.jp/contests/abc138/tasks/abc138_d

各頂点に足す値を置いてから、DFS の順（親が先）に親の値を子へ足す。

提出用の1ファイルは `scripts/bundle verify/ABC138D.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let q ← sc.nat
  let mut edges := #[]
  for _ in [0:n-1] do
    let a ← sc.nat
    let b ← sc.nat
    edges := edges.push (a - 1, b - 1)
  let mut cnt := Array.replicate n 0
  for _ in [0:q] do
    let p ← sc.nat
    let x ← sc.nat
    cnt := cnt.modify (p - 1) (· + x)
  let (order, parent) := dfsOrder (adjList n edges) 0
  for v in order do
    if let some p := parent[v]! then
      let x := cnt[p]!
      cnt := cnt.modify v (· + x)
  printArr cnt
