import Cplib.Idiom.Core.Input
import Cplib.DataStructure.LazySegTree.Basic
import Cplib.Math.ModInt.Basic
/-!
AtCoder Library Practice Contest K - Range Affine Range Sum
https://atcoder.jp/contests/practice2/tasks/practice2_k

提出用の1ファイルは `scripts/bundle verify/Practice2K.lean` で作る。
-/
open Cplib

abbrev Mint := ModInt 998244353

/-- 値は (和, 長さ)、作用 (b, c) は x ↦ b * x + c。 -/
def affineSum : LazyOps (Mint × Mint) (Mint × Mint) :=
  { op := fun x y => (x.1 + y.1, x.2 + y.2)
    e := (0, 0)
    mapping := fun f x => (f.1 * x.1 + f.2 * x.2, x.2)
    comp := fun f g => (f.1 * g.1, f.1 * g.2 + f.2) }

def main : IO Unit := do
  let sc ← Scanner.ofStdin
  let n ← sc.nat
  let q ← sc.nat
  let a ← sc.nats n
  let mut st := LazySegTree.ofArray affineSum (a.map fun x => (ModInt.ofNat x, 1))
  let mut out := ""
  for _ in [0:q] do
    let t ← sc.nat
    let l ← sc.nat
    let r ← sc.nat
    if t == 0 then
      let b ← sc.nat
      let c ← sc.nat
      st := st.apply l r (ModInt.ofNat b, ModInt.ofNat c)
    else
      out := out ++ toString (st.prod l r).1 ++ "\n"
  IO.print out
