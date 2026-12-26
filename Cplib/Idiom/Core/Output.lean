-- @snippet output: 配列の出力・Yes/No（Lean本体のみ）
/-!
出力の定型。大きな出力は文字列を組み立ててから一度に出す。
-/
namespace Cplib

/-- 配列を区切り文字でつないだ文字列にする。 -/
def joinArr {α : Type} [ToString α] (a : Array α) (sep : String := " ") : String := Id.run do
  let mut s := ""
  let mut first := true
  for x in a do
    if first then first := false else s := s ++ sep
    s := s ++ toString x
  return s

/-- 配列を空白区切りで1行に出力する。 -/
def printArr {α : Type} [ToString α] (a : Array α) : IO Unit :=
  IO.println (joinArr a)

/-- 配列を1要素1行で出力する。 -/
def printLines {α : Type} [ToString α] (a : Array α) : IO Unit :=
  IO.print (joinArr a "\n" ++ "\n")

/-- 条件に応じて Yes / No を出力する。 -/
def printYesNo (b : Bool) : IO Unit :=
  IO.println (if b then "Yes" else "No")

end Cplib
