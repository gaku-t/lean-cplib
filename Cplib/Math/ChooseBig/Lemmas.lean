import Cplib.Math.ChooseBig.Basic
import Mathlib.Data.Nat.Choose.Basic
/-!
n が大きいときの nCk の性質（提出には使わない）。

k > n で 0 になることの証明と、mathlib の `Nat.choose` などとの突き合わせ。
-/
namespace Cplib.ModInt

/-- k > n なら nCk = 0。 -/
theorem chooseBig_of_lt {m n k : Nat} (h : n < k) :
    (chooseBig n k : ModInt m) = ofNat 0 := by
  simp [chooseBig, h]

end Cplib.ModInt

/-! ## 計算の確認（`#guard` はビルド時に実行され、偽ならエラー） -/

namespace Cplib.ModInt.CheckChooseBig

abbrev P := 1000000007

-- mathlib の `Nat.choose`（定義そのもの）と、n ≤ 16 の全部で一致。
#guard (List.range 17).all fun n => (List.range 18).all fun k =>
  (chooseBig n k : ModInt P).val == Nat.choose n k % P

-- 階乗の式 n! / (k! (n-k)!) と、n ≤ 50 の全部で一致。
#guard (List.range 51).all fun n => (List.range 52).all fun k =>
  (chooseBig n k : ModInt P).val ==
    (if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) % P else 0)

-- n が法より大きくてもよい：n = 10^18 + 3 のとき、nC3 を整数で計算した値と一致。
#guard let n := 10 ^ 18 + 3
  (chooseBig n 3 : ModInt P).val == n * (n - 1) * (n - 2) / 6 % P

-- 対称性 nCk = nC(n-k)（n = 1000）。
#guard (List.range 1001).all fun k =>
  (chooseBig 1000 k : ModInt P) == chooseBig 1000 (1000 - k)

end Cplib.ModInt.CheckChooseBig
