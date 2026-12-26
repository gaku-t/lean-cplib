import Cplib.Math.Factor.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
/-!
素因数分解の性質（提出には使わない）。

素因数を全部掛けると元の数に戻ることの証明と、素朴な計算との突き合わせ。
-/
namespace Cplib

theorem prod_primeFactorsAux (fuel n f : Nat) (acc : Array Nat) (hn : 1 ≤ n) :
    (primeFactorsAux fuel n f acc).toList.prod = acc.toList.prod * n := by
  induction fuel generalizing n f acc with
  | zero =>
    simp only [primeFactorsAux]
    split
    · have : n = 1 := by omega
      simp [this]
    · simp
  | succ fuel ih =>
    simp only [primeFactorsAux]
    split
    · split
      · have : n = 1 := by omega
        simp [this]
      · simp
    · split
      · rename_i h
        have hd : f ∣ n := Nat.dvd_of_mod_eq_zero h
        have hpos : 1 ≤ n / f :=
          Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
        rw [ih _ _ _ hpos]
        simp [Nat.mul_assoc, Nat.mul_div_cancel' hd]
      · exact ih _ _ _ hn

/-- 素因数を全部掛けると元の数に戻る。 -/
theorem prod_primeFactors {n : Nat} (hn : 1 ≤ n) : (primeFactors n).toList.prod = n := by
  simp [primeFactors, prod_primeFactorsAux _ _ _ _ hn]

end Cplib

/-! ## 計算の確認（`#guard` はビルド時に実行され、偽ならエラー） -/

namespace Cplib.FactorCheck

def isPrimeNaive (n : Nat) : Bool := 2 ≤ n && (List.range n).all fun d => d < 2 || n % d != 0

#guard primeFactors 840 == #[2, 2, 2, 3, 5, 7]
#guard factorize 840 == #[(2, 3), (3, 1), (5, 1), (7, 1)]
#guard divisors 12 == #[1, 2, 3, 4, 6, 12]
#guard primeFactors 0 == #[] && primeFactors 1 == #[] && divisors 0 == #[] && divisors 1 == #[1]

-- 並ぶ数は全部素数で、指数つきの形も掛け戻すと元の数になる（n ≤ 300）。
#guard (List.range 300).all fun i =>
  let n := i + 1
  (primeFactors n).all isPrimeNaive && (factorize n).foldl (fun x (p, e) => x * p ^ e) 1 == n

-- 約数は、1 … n を全部試した結果と一致（n ≤ 300）。
#guard (List.range 301).all fun n =>
  (divisors n).toList == (List.range (n + 1)).filter fun d => d != 0 && n % d == 0

end Cplib.FactorCheck
