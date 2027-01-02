import Pinwheel.Collective.RectanglePublish

/-! Program arbitrary static readout groups. Only two publisher programs depend on the label pair. -/
namespace Pinwheel.Collective.Rectangle

open Standings (Field Member Column)
variable {j k n : Nat} {ls : List (List Box)} {l : List Box} {x y : Label}
variable {i : Port}
open Listen (bits)
variable {lhs rhs : List (Label → Bool)} {d : Nat}
  {u w : Port → List Checkpoint.Test}
open Program.StreamingReady Pipeline
open Duplex (stop stamp observed)
variable {depth height : Nat} {b0 : Inhibit.Board depth Port} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
variable {start : Nat}

def issue (lhs rhs : List (Label → Bool)) (u w : Port → List Checkpoint.Test) (x y : Label) :=
  program sender reader Standings.always (data lhs rhs x y) u w

theorem publication {τ : Port → Box} (l : Side n d (firstCode lhs) (leftTest τ) u)
    (r : Side n d (secondCode rhs) (rightTest τ) w) :
    let words := data lhs rhs x y
    let f := Standings.label (publish lhs rhs x y)
    d = words.length ∧ (∀ i, f i < 2^words.length) ∧ Standings.Same words.length f words ∧
    Shown words.length (firstCode lhs) (secondCode rhs)
      (Standings.roster (wiring ls) sender Standings.always words.length f) x y := by
  have b : lhs.length+1 = d := l.size
  have h : lhs.length = rhs.length := Nat.succ.inj (b.trans r.size.symm)
  have e : Standings.Same (publish lhs rhs x y).length (Standings.label (publish lhs rhs x y))
      (data lhs rhs x y) := Standings.valid
  have m := (publishLength (x:=x) (y:=y) h).trans b
  have y1 : d = (data lhs rhs x y).length := m.symm.trans e.1.symm
  rw [←e.1] at e
  have fit : ∀ i, Standings.label (publish lhs rhs x y) i < 2^(data lhs rhs x y).length :=
    by rw [y1.symm,←m]; exact Standings.label_fit _
  have t := display h (b.trans y1) fit (provided (ls:=ls) (x:=x) (y:=y) h)
  exact ⟨y1,fit,e,t⟩

theorem broadcast (l : Side n d (firstCode lhs) (leftTest question) u)
    (r : Side n d (secondCode rhs) (rightTest question) w)
    (px : x.length = n) (py : y.length = n)
    (v : Checkpoint.Connected b0 (wiring ls) meter rx (oddAt (issue lhs rhs u w x y).length) start
      (issue lhs rhs u w x y) (groups 0 ls.length)) :
    Cadence.Sample rx (start+1) (arrive start (issue lhs rhs u w x y).length ls x y)
      (read ls x y = true) := by
  obtain ⟨len,fit,e,t⟩ := publication (ls:=ls) (x:=x) (y:=y) l r
  rw [len] at l r
  have p := physical roles fit e dedicated l r px py t v
  simpa only [installed,issue] using p

theorem issueSize (h : lhs.length = rhs.length) :
    (issue lhs rhs u w x y).length = 1 + 2*(lhs.length+2) := by
  have a : (data lhs rhs x y).length = (publish lhs rhs x y).length := Standings.valid.1
  have e : Standings.Same (data lhs rhs x y).length (Standings.label (publish lhs rhs x y))
      (data lhs rhs x y) := by rw [a]; exact Standings.valid
  rw [issue,program,Checkpoint.width (same e),a,publishLength h]
  simp [Checkpoint.blocks,Standings.slots]
  omega

end Pinwheel.Collective.Rectangle
