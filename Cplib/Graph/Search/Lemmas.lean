import Cplib.Graph.Search.Basic
/-!
グラフ探索の計算の確認（提出には使わない）。正しさの証明はこれから足す。
-/
namespace Cplib.GraphCheck

/-- 0-1-2-3 の道、0-2 の近道、離れた 4-5。 -/
def g := adjList 6 #[(0, 1), (1, 2), (2, 3), (0, 2), (4, 5)]

#guard g == #[#[1, 2], #[0, 2], #[1, 3, 0], #[2], #[5], #[4]]
#guard bfs g 0 == #[some 0, some 1, some 1, some 2, none, none]
#guard dfsOrder g 0 == (#[0, 1, 2, 3], #[none, some 0, some 1, some 2, none, none])
#guard bfs (adjList 3 #[(0, 1), (2, 1)] (directed := true)) 0 == #[some 0, some 1, none]

end Cplib.GraphCheck
