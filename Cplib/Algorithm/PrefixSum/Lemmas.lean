import Cplib.Algorithm.PrefixSum.Basic
/-!
累積和の計算の確認（提出には使わない）。正しさの証明はこれから足す。
-/
namespace Cplib.PrefixSumCheck

def naive (a : Array Int) (l r : Nat) : Int := (a.extract l r).foldl (· + ·) 0

#guard (List.range 8).all fun n =>
  let a := (Array.range n).map fun (i : Nat) => (i * i : Int) - 5
  let c := CumSum.ofArray a
  (List.range (n + 1)).all fun l => (List.range (n + 1)).all fun r => r < l || c.sum l r == naive a l r

#guard
  let a := (Array.range 4).map fun (i : Nat) => (Array.range 5).map fun (j : Nat) =>
    (((i * 7 + j * j) % 11 : Nat) : Int) - 4
  let c := CumSum2D.ofArray a
  (List.range 5).all fun r1 => (List.range 5).all fun r2 =>
    (List.range 6).all fun c1 => (List.range 6).all fun c2 => r2 < r1 || c2 < c1 ||
      c.sum r1 c1 r2 c2 == (a.extract r1 r2).foldl (fun s row => s + naive row c1 c2) 0

end Cplib.PrefixSumCheck
