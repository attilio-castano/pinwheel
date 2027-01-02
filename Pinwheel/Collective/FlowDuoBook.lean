import Pinwheel.Collective.FlowDuoWords

/-! Reuse the five laws of the same row compiler as Trio. Simultaneous
ballots lower the worst price of a pivot from seventeen to twelve. -/
namespace Pinwheel.Collective.Flow.Duo

open Duplex Screen

variable {ι ρ : Type} {g : List ι} {x y d : Mask ι} {b : Bool}

def book (ι : Type) : Row.Library ι (Cmd ι) :=
  ⟨fun d => proper.map (rename d),fun d => full.map (rename d),
    fun d => put.map (rename d),Cmd.A⟩

theorem time : Row.Bounded (book ι) 12 := by
  constructor <;> simp [book,proper,full,put,stem]

theorem sameA : Row.run (emit b) g (enroll x) [Cmd.A d] = Trio.run g (enroll x) [.A d] := by
  change step g (emit b (.A d)) (enroll x) = _
  rw [early_step]
  rfl

theorem correct [DecidableEq ι] [DecidableEq (Mask ι)] (c : Covers g) :
    Row.Correct (book ι) g (emit b) := by
  constructor
  · exact fun _ => valid
  · exact fun _ h _ => two c h (proper_check b)
  · exact fun _ h _ => two c h (full_check b)
  · exact fun _ h _ => two c h (put_check b)
  · intro i h z
    exact sameA.trans (Trio.one c h)
  exact fun _ => sameA.trans (Trio.merge_full c)

open Colors

variable {n : Nat} {z : SetOf n} {f : SetOf n → SetOf n}

local instance instEq : DecidableEq (SetOf n) := InPlace.equal

def compile (f : SetOf n → SetOf n) := (book (Fin n)).compile f
def start (f : SetOf n → SetOf n) (z : SetOf n) := Cmd.A (opposite z) :: compile f

theorem universal : Moves (List.finRange n) (enroll z) (tape b (compile f)) (enroll (f z)) := by
  exact (correct List.mem_finRange).universal

theorem slots : (tape b (compile f)).length ≤ 36*2^n := by
  exact time.slots

theorem load (c : Covers g) : Moves g (forget initial) (tape b [.A (opposite x)]) (enroll x) := by
  apply ordered_move valid
  change step g (emit b (.A (opposite x))) (forget initial) = _
  rw [early_step]
  obtain ⟨r,h,t⟩ := Trio.load (z:=x) c
  have k := (ordered_macro (s:=forget initial) (g:=g) (Trio.valid (w:=[.A (opposite x)]))) _ decode_encode
  rw [h _ decode_encode] at k
  exact (congrArg Report.finish k.symm).trans t

theorem ready : Moves (List.finRange n) (forget initial) (tape b (start f z)) (enroll (f z)) := by
  exact (load List.mem_finRange).trans universal

end Pinwheel.Collective.Flow.Duo
