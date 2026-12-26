import Cplib.Idiom.Core.Input
import Cplib.Algorithm.Bisect.Basic
import Cplib.Algorithm.Compress.Basic
/-!
ABC077 C / ARC084 A - Snuke Festival
https://atcoder.jp/contests/arc084/tasks/arc084_a

B の各要素について、それより小さい A の個数 × 大きい C の個数を足す。

提出用の1ファイルは `scripts/bundle verify/ARC084A.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let a := sortArr (← sc.nats n)
  let b ← sc.nats n
  let c := sortArr (← sc.nats n)
  let mut ans := 0
  for x in b do
    ans := ans + bisectLeft a x * (n - bisectRight c x)
  IO.println ans
