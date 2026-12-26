import Cplib.Math.Combination.Basic
import Mathlib.Data.Nat.Choose.Basic
/-!
二項係数の表の性質（提出には使わない）。

範囲外（k > n）で 0 になることの証明と、mathlib の `Nat.choose` などとの突き合わせ。
表の中身が本当に階乗とその逆元になっていることの証明はこれから足す。
-/
namespace Cplib.Combination

variable {m : Nat}

/-- k > n なら nCk = 0。 -/
theorem choose_of_lt (c : Combination m) {n k : Nat} (h : n < k) :
    c.choose n k = ModInt.ofNat 0 := by
  simp [choose, Nat.not_le.mpr h]

/-- k > n なら nPk = 0。 -/
theorem perm_of_lt (c : Combination m) {n k : Nat} (h : n < k) :
    c.perm n k = ModInt.ofNat 0 := by
  simp [perm, Nat.not_le.mpr h]

/-- 0 種類から 0 個選ぶ方法は 1 通り。 -/
theorem multichoose_zero_zero (c : Combination m) :
    c.multichoose 0 0 = ModInt.ofNat 1 := by
  simp [multichoose]

/-- 0 種類から 1 個以上は選べない。 -/
theorem multichoose_zero_succ (c : Combination m) (k : Nat) :
    c.multichoose 0 (k + 1) = ModInt.ofNat 0 := by
  simp [multichoose]

end Cplib.Combination

/-! ## 計算の確認（`#guard` はビルド時に実行され、偽ならエラー） -/

namespace Cplib.Combination.Check

abbrev P := 998244353

def c50 : Combination P := Combination.create 50

-- mathlib の `Nat.choose`（定義そのもの）と、n ≤ 16 の全部で一致。
#guard (List.range 17).all fun n => (List.range 18).all fun k =>
  (c50.choose n k).val == Nat.choose n k % P

-- 階乗の式 n! / (k! (n-k)!) と、n ≤ 50 の全部で一致（50! は P より大きいので余りの確認になる）。
#guard (List.range 51).all fun n => (List.range 52).all fun k =>
  (c50.choose n k).val ==
    (if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) % P else 0)

-- 順列 nPk = n! / (n-k)!。
#guard (List.range 51).all fun n => (List.range 52).all fun k =>
  (c50.perm n k).val == (if k ≤ n then n.factorial / (n - k).factorial % P else 0)

-- 重複組合せ nHk = (n+k-1)Ck（n + k ≤ 51 の範囲）。
#guard (List.range 26).all fun n => (List.range 26).all fun k =>
  (c50.multichoose n k).val ==
    (if n = 0 then (if k = 0 then 1 else 0)
     else (n + k - 1).factorial / (k.factorial * (n - 1).factorial) % P)

-- 表の両端と、逆元が本当に逆元であること。
#guard (List.range 51).all fun n => (c50.fact n * c50.invFact n).val == 1

-- 大きさ 0 の表でも 0C0 = 1。
#guard ((Combination.create 0 : Combination P).choose 0 0).val == 1

-- 小さい素数 7（表は 0 … 6 まで）。
#guard let c : Combination 7 := Combination.create 6
  (List.range 7).all fun n => (List.range 7).all fun k =>
    (c.choose n k).val == Nat.choose n k % 7

end Cplib.Combination.Check
