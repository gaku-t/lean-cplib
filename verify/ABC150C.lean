import Cplib.Idiom.Core.Input
import Cplib.Algorithm.Permutations.Basic
/-!
ABC150 C - Count Order
https://atcoder.jp/contests/abc150/tasks/abc150_c

全部の順列を辞書順に並べ、P と Q が何番目かを調べる。

提出用の1ファイルは `scripts/bundle verify/ABC150C.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let p := (← sc.nats n).toList
  let q := (← sc.nats n).toList
  let ps := permutations ((List.range n).map (· + 1))
  let a : Int := ps.idxOf p
  let b : Int := ps.idxOf q
  IO.println (a - b).natAbs
