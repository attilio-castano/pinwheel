import Pinwheel.Collective.CoverageCheck

/-! Suggest a finite certificate. The search starts at all 630
unordered pairs. It can forget every earlier miss when the
remaining allowance already pays for an arbitrary fresh pair.
No part of this heuristic is required by the soundness proof. -/
namespace Pinwheel.Collective.Feedback.Density

private def encode (m : Mark) :=
  m.q + 64*m.side.toNat + 128*m.missed.toNat + 256*m.odd.toNat + 512*m.remaining

private def bits (d : Shift) :=
  d.swap.toNat + 2*d.left.toNat + 4*d.right.toNat

private def pack (s : Row) :=
  let v := s.paths.foldr (fun m x => (x <<< 11) + encode m) 0
  (v <<< 64) + (s.choices <<< 13) + 256*s.paths.length + 32*s.quota + s.rank

private def move (p : Mode) (s : Row) (a : Cell) : Option (Row × Shift) := Id.run do
  let slot := if s.rank = 0 && a == .ask then Cell.zero else a
  let ms := (layer p s.paths slot).eraseDups
  unless Allowed p ms do return none
  let x := (ms.find? fun m => !m.missed && !m.side).getD default
  let y := (ms.find? fun m => !m.missed && m.side).getD default
  let d : Shift := ⟨decide (x.q > y.q), x.odd, y.odd⟩
  let r := if s.rank = 0 then 0 else s.rank + cost p - 3*a.query.toNat
  if r ≥ 8+credit p+bonus p (initial p) then
    return some (⟨r,0,starts (min x.q y.q) (max x.q y.q),0⟩,d)
  let next := (ms.map (rename d)).mergeSort (fun m n => encode m ≤ encode n)
  return some (⟨r,s.quota-a.query.toNat,next,0⟩,d)

deriving instance Inhabited for Row

/-- Store up to 20 paths in each 288-bit row. The three links
use 13 bits per destination and three bits per relabeling. -/
def generate (p : Mode) : Book := Id.run do
  let mut rows : Array Row := #[]
  let mut ids : Std.HashMap (List Mark × Nat) Nat := ∅
  let mut queue := #[]
  for i in [:36] do
    for j in [i+1:36] do
      ids := ids.insert (starts i j,initial p) rows.size
      queue := queue.push rows.size
      rows := rows.push ⟨8+credit p,initial p,starts i j,0⟩
  for t in [:8192] do
    if t ≥ queue.size then break
    let i := queue[t]!
    let s := rows[i]!
    let mut links := 0
    for a in [Cell.zero,.one,.ask] do
      let some (u,d) := move p s a | continue
      let key := (u.paths,u.quota)
      let j := ids.getD key rows.size
      if j == rows.size then
        ids := ids.insert key j
        rows := rows.push u
        queue := queue.push j
      else if u.rank < rows[j]!.rank then
        rows := rows.set! j u
        queue := queue.push j
      links := links + ((j + 8192*bits d) <<< (16*a.id))
    rows := rows.set! i {rows[i]! with choices := links}
  if rows.size > 8192 || rows.any (fun s => s.paths.length > 20 || s.rank > 31) then
    return ⟨0,0⟩
  return ⟨rows.size,rows.foldr (fun r z => (z <<< 288)+pack r) 0⟩

end Pinwheel.Collective.Feedback.Density
