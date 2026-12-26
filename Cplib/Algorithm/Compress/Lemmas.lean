import Cplib.Algorithm.Compress.Basic
/-!
座標圧縮の性質（提出には使わない）。
-/
namespace Cplib

/-- 整列しても、並べ替えになっているだけで要素は変わらない。 -/
theorem perm_sortArr {α : Type} [LT α] [DecidableLT α] (a : Array α) :
    (sortArr a).toList.Perm a.toList := by
  simpa [sortArr] using List.mergeSort_perm a.toList _

end Cplib

#guard Cplib.compress #[30, 10, 30, 20] == (#[2, 0, 2, 1], #[10, 20, 30])
#guard Cplib.compress (#[] : Array Nat) == (#[], #[])
#guard Cplib.sortArr #[(2 : Int), -3, 5, -3, 0] == #[-3, -3, 0, 2, 5]

-- 順位は「自分より小さい値の種類の数」で、vals から元の値に戻せる。
#guard (List.range 30).all fun n =>
  let a := (Array.range n).map fun i => i * i % 17
  let (ranks, vals) := Cplib.compress a
  ranks.map (fun r => vals[r]!) == a &&
    ranks == a.map fun x => ((List.range 17).filter fun v => v < x && a.contains v).length
