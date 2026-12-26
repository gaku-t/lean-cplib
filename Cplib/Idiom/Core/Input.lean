-- @snippet input: 標準入力を一括で読むスキャナ（Lean本体のみ）
/-!
標準入力をまとめてバイト列で読み、空白区切りのトークンを順に取り出す。
Lean 本体だけで書いているので、Batteries のないジャッジでもそのまま貼れる。

使い方:
  let sc ← Cplib.Scanner.ofStdin
  let n ← sc.nat
  let a ← sc.nats n
-/
namespace Cplib

/-- ストリームを終わりまで読んでバイト列で返す。 -/
partial def readAllBytes (s : IO.FS.Stream) (acc : ByteArray := ByteArray.empty) :
    IO ByteArray := do
  let chunk ← s.read 65536
  if chunk.isEmpty then
    return acc
  else
    readAllBytes s (acc ++ chunk)

/-- 空白区切りのトークンを先頭から順に読むスキャナ。 -/
structure Scanner where
  data : ByteArray
  pos : IO.Ref Nat

namespace Scanner

/-- 標準入力を全部読んでスキャナを作る。 -/
def ofStdin : IO Scanner := do
  let data ← readAllBytes (← IO.getStdin)
  return { data, pos := ← IO.mkRef 0 }

/-- 文字列からスキャナを作る（テスト用）。 -/
def ofString (s : String) : IO Scanner := do
  return { data := s.toUTF8, pos := ← IO.mkRef 0 }

@[inline] private def isSpace (b : UInt8) : Bool :=
  b == 32 || b == 10 || b == 13 || b == 9

private partial def skipSpaces (d : ByteArray) (i : Nat) : Nat :=
  if h : i < d.size then
    if isSpace d[i] then skipSpaces d (i + 1) else i
  else i

private partial def tokenEnd (d : ByteArray) (i : Nat) : Nat :=
  if h : i < d.size then
    if isSpace d[i] then i else tokenEnd d (i + 1)
  else i

private partial def parseDigits (d : ByteArray) (i stop acc : Nat) : Nat :=
  if h : i < stop ∧ i < d.size then
    parseDigits d (i + 1) stop (acc * 10 + (d[i].toNat - 48))
  else acc

/-- 次のトークンの範囲 [開始, 終了) を返し、読み位置を進める。 -/
def nextRange (sc : Scanner) : IO (Nat × Nat) := do
  let i := skipSpaces sc.data (← sc.pos.get)
  let j := tokenEnd sc.data i
  sc.pos.set j
  return (i, j)

/-- 次のトークンを文字列で読む。 -/
def str (sc : Scanner) : IO String := do
  let (i, j) ← sc.nextRange
  return String.fromUTF8! (sc.data.extract i j)

/-- 次のトークンを自然数で読む。 -/
def nat (sc : Scanner) : IO Nat := do
  let (i, j) ← sc.nextRange
  return parseDigits sc.data i j 0

/-- 次のトークンを整数で読む（先頭の - に対応）。 -/
def int (sc : Scanner) : IO Int := do
  let (i, j) ← sc.nextRange
  if h : i < sc.data.size then
    if sc.data[i] == 45 then
      return -((parseDigits sc.data (i + 1) j 0 : Nat) : Int)
  return (parseDigits sc.data i j 0 : Int)

/-- 自然数を n 個読む。 -/
def nats (sc : Scanner) (n : Nat) : IO (Array Nat) := do
  let mut a := Array.mkEmpty n
  for _ in [0:n] do
    a := a.push (← sc.nat)
  return a

/-- 整数を n 個読む。 -/
def ints (sc : Scanner) (n : Nat) : IO (Array Int) := do
  let mut a := Array.mkEmpty n
  for _ in [0:n] do
    a := a.push (← sc.int)
  return a

/-- 文字列を n 個読む。 -/
def strs (sc : Scanner) (n : Nat) : IO (Array String) := do
  let mut a := Array.mkEmpty n
  for _ in [0:n] do
    a := a.push (← sc.str)
  return a

end Scanner

end Cplib
