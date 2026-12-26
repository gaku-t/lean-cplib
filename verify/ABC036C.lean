import Cplib.Idiom.Core.Input
import Cplib.Algorithm.Compress.Basic
import Cplib.Idiom.Core.Output
/-!
ABC036 C - 座圧
https://atcoder.jp/contests/abc036/tasks/abc036_c

座標圧縮の結果をそのまま出力する。

提出用の1ファイルは `scripts/bundle verify/ABC036C.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let a ← sc.nats n
  printLines (compress a).1
