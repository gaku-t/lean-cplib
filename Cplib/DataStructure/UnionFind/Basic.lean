-- @snippet unionfind: Union-Find（素集合、Lean本体のみ）
/-!
Union-Find（素集合データ構造, DSU）。要素は 0 … n-1。

- `merge a b`   : a と b の集合をつなぐ          O(log n)
- `same a b`    : a と b が同じ集合か            O(log n)
- `find a`      : a の集合の代表元               O(log n)
- `groupSize a` : a の集合の要素数               O(log n)
- `groups`      : 集合ごとの要素の配列           O(n log n)

大きい集合の下に小さい集合をつなぐ（union by size）ので、木の高さは log₂ n 以下。
経路圧縮はしないので、`find` は状態を変えない普通の関数になり、使い方が簡単になる。

使い方:
  let mut uf := Cplib.UnionFind.create n
  uf := uf.merge a b
  if uf.same a b then …

配列が他から参照されていなければ、Lean は配列をその場で書き換えるので、
`let mut uf` に入れ直して使えば速い。
範囲外の要素は、自分だけの集合として扱う（merge しても何も起きない）。
-/
namespace Cplib

structure UnionFind where
  /-- 親。代表元なら自分自身。 -/
  parent : Array Nat
  /-- 代表元のところに集合の要素数を持つ。 -/
  sz : Array Nat

namespace UnionFind

/-- 要素数 n、全部ばらばらの状態を作る。 -/
def create (n : Nat) : UnionFind := ⟨Array.range n, Array.replicate n 1⟩

/-- 要素数。 -/
def size (uf : UnionFind) : Nat := uf.parent.size

/-- 親をたどって代表元を探す（fuel 回まで）。 -/
def findAux (parent : Array Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let p := parent.getD x x
    if p = x then x else findAux parent fuel p

/-- a の集合の代表元。 -/
def find (uf : UnionFind) (a : Nat) : Nat := findAux uf.parent uf.parent.size a

/-- a と b が同じ集合か。 -/
def same (uf : UnionFind) (a b : Nat) : Bool := uf.find a == uf.find b

/-- a の集合の要素数。 -/
def groupSize (uf : UnionFind) (a : Nat) : Nat := uf.sz.getD (uf.find a) 1

/-- a と b の集合をつなぐ。 -/
def merge (uf : UnionFind) (a b : Nat) : UnionFind :=
  let ra := uf.find a
  let rb := uf.find b
  let ⟨parent, sz⟩ := uf
  if ra = rb ∨ parent.size ≤ ra ∨ parent.size ≤ rb then ⟨parent, sz⟩
  else
    let sa := sz.getD ra 1
    let sb := sz.getD rb 1
    -- 大きい方（同じなら ra）を新しい代表元にする
    let big := if sa < sb then rb else ra
    let small := if sa < sb then ra else rb
    ⟨parent.setIfInBounds small big, sz.setIfInBounds big (sa + sb)⟩

/-- 集合ごとの要素の配列。集合は最小の要素の順、各集合の中は昇順。 -/
def groups (uf : UnionFind) : Array (Array Nat) := Id.run do
  let n := uf.size
  -- 代表元ごとに、出力での番号を振る
  let mut idx : Array Nat := Array.replicate n n
  let mut out : Array (Array Nat) := #[]
  for i in [0:n] do
    let r := uf.find i
    let k := idx.getD r n
    if k == n then
      idx := idx.setIfInBounds r out.size
      out := out.push #[i]
    else
      out := out.modify k (·.push i)
  return out

end UnionFind

end Cplib
