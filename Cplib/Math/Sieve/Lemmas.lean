import Cplib.Math.Sieve.Basic
/-!
素数の篩の計算の確認（提出には使わない）。正しさの証明はこれから足す。
-/
namespace Cplib.SieveCheck

def isPrimeNaive (n : Nat) : Bool := 2 ≤ n && (List.range n).all fun d => d < 2 || n % d != 0

-- 上限 n = 0 … 130 のどれでも、1 つずつ調べた結果と一致。
#guard (List.range 131).all fun n =>
  sieve n == (Array.range (n + 1)).map isPrimeNaive &&
    primesUpTo n == (Array.range (n + 1)).filter isPrimeNaive
#guard (primesUpTo 100000).size == 9592

end Cplib.SieveCheck
