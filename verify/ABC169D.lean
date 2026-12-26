import Cplib.Idiom.Core.Input
import Cplib.Math.Factor.Basic
/-!
ABC169 D - Div Game
https://atcoder.jp/contests/abc169/tasks/abc169_d

素数ごとに、指数 e から 1, 2, 3, … と引ける回数を数えて足す。

提出用の1ファイルは `scripts/bundle verify/ABC169D.lean` で作る。
-/
open Cplib

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let mut ans := 0
  for (_, e) in factorize n do
    let mut rest := e
    for k in [1:e+1] do
      if rest < k then break
      rest := rest - k
      ans := ans + 1
  IO.println ans
