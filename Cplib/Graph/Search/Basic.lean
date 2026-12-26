-- @snippet graph: グラフの BFS・DFS（隣接リスト、Lean本体のみ）
/-!
重みなしグラフの探索。頂点は 0 … n-1、隣接リストは `Array (Array Nat)`。

- `adjList n edges (directed := false)` : 辺の配列から隣接リストを作る     O(n + m)
- `bfs g s`      : 始点 s からの最短距離（届かない頂点は none）            O(n + m)
- `dfsOrder g s` : DFS で訪れた順の頂点と、各頂点の親（始点と届かない頂点は none）O(n + m)

dfsOrder は再帰を使わないので、深いグラフでもスタックがあふれない。木 DP は、
訪れた順の逆に回せば子から親へ、そのまま回せば親から子へ計算できる。

使い方:
  let g := Cplib.adjList n edges        -- edges : Array (Nat × Nat)、0 始まり
  let dist := Cplib.bfs g 0
  let (order, parent) := Cplib.dfsOrder g 0
  for v in order.reverse do             -- 部分木の大きさ
    if let some p := parent[v]! then
      size := size.modify p (· + size[v]!)
-/
namespace Cplib

/-- 辺の配列から隣接リストを作る。 -/
def adjList (n : Nat) (edges : Array (Nat × Nat)) (directed : Bool := false) :
    Array (Array Nat) := Id.run do
  let mut g : Array (Array Nat) := Array.replicate n #[]
  for (u, v) in edges do
    g := g.modify u (·.push v)
    if !directed then g := g.modify v (·.push u)
  return g

/-- 始点 s からの最短距離。届かない頂点は none。 -/
def bfs (g : Array (Array Nat)) (s : Nat) : Array (Option Nat) := Id.run do
  let mut dist : Array (Option Nat) := (Array.replicate g.size none).setIfInBounds s (some 0)
  -- que に入る頂点は高々 n 個なので、i 番目を順に見れば待ち行列になる
  let mut que := #[s]
  for i in [0:g.size] do
    let some u := que[i]? | break
    let d := (dist.getD u none).getD 0
    for v in g.getD u #[] do
      if (dist.getD v (some 0)).isNone then
        dist := dist.setIfInBounds v (some (d + 1))
        que := que.push v
  return dist

/-- DFS で訪れた順の頂点と、各頂点の親。再帰なし。 -/
def dfsOrder (g : Array (Array Nat)) (s : Nat) : Array Nat × Array (Option Nat) := Id.run do
  let mut order : Array Nat := #[]
  let mut parent : Array (Option Nat) := Array.replicate g.size none
  let mut visited := Array.replicate g.size false
  let mut stack : List (Nat × Option Nat) := [(s, none)]
  -- 積まれるのは始点と各辺の両端だけなので、この回数で必ず空になる
  for _ in [0:g.foldl (fun c a => c + a.size) 1] do
    match stack with
    | [] => break
    | (u, p) :: rest =>
      stack := rest
      if !(visited.getD u true) then
        visited := visited.setIfInBounds u true
        parent := parent.setIfInBounds u p
        order := order.push u
        -- 隣接リストの前にある頂点から訪れるように、後ろから積む
        stack := (g.getD u #[]).foldr
          (fun v st => if visited.getD v true then st else (v, some u) :: st) stack
  return (order, parent)

end Cplib
