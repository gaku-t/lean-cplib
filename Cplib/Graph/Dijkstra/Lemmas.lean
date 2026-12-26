import Cplib.Graph.Dijkstra.Basic
/-!
ダイクストラ法の計算の確認（提出には使わない）。正しさの証明はこれから足す。
-/
namespace Cplib.DijkstraCheck

/-- ベルマン・フォード法（n 回の緩和）で求めた距離。 -/
def naive (n : Nat) (edges : Array (Nat × Nat × Nat)) (s : Nat) : Array (Option Nat) := Id.run do
  let mut d : Array (Option Nat) := (Array.replicate n none).setIfInBounds s (some 0)
  for _ in [0:n] do
    for (u, v, w) in edges do
      if let some x := d[u]! then
        if (d[v]!.map fun y => decide (x + w < y)).getD true then d := d.set! v (some (x + w))
  return d

-- 有向グラフ 60 個で、素朴な方法と一致（重み 0・届かない頂点を含む）。
#guard (List.range 60).all fun t =>
  let n := t % 8 + 1
  let edges := (Array.range (t % 13)).map fun i =>
    ((i * 7 + t) % n, (i * i + 3 * t + 1) % n, (i * 5 + t) % 9)
  dijkstra (adjListW n edges (directed := true)) 0 == naive n edges 0

end Cplib.DijkstraCheck
