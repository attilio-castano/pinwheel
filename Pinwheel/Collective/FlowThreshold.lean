import Pinwheel.Collective.FlowSmall

/-! Conditional release changes the two-bit algebra. We can implement
every map with only one hold in eleven slots and six clean helpers. -/
namespace Pinwheel.Collective.Flow

open Duplex
open Revival (Live)

namespace TwoBit

variable {x y : Word} {p : Live Small} {f : Word → Word}

def sendWord (f : Word → Word) :=
  [turn f lo,clear,turn f ltBit,polar false,turn f rtBit,polar true,turn f hi]

def circuit (f : Word → Word) := checkBits ++ sendWord f

theorem zero : solo ports clear Revival.full = start lo := by
  funext i
  rcases i with ((j|k)|b)
  · rfl
  · rfl
  cases b <;> rfl

theorem firstBit : solo ports (polar false) Revival.full = start ltBit := by
  funext i
  rcases i with ((j|k)|b)
  · rfl
  · rfl
  cases b <;> rfl

theorem secondBit : solo ports (polar true) Revival.full = start rtBit := by
  funext i
  rcases i with ((j|k)|b)
  · rfl
  · rfl
  cases b <;> rfl

theorem all : Revival.full = start hi := by
  funext i
  rcases i with (j|b)
  · rfl
  cases b <;> rfl

theorem rest_zero (b) : solo ports (polar b) (start lo) = start lo := by
  cases b <;> rfl

theorem rest_first : solo ports (polar true) (start ltBit) = start ltBit := by
  rfl

theorem never (e : f x ≠ y) (z : Word) : solo ports (turn f y) (start z) = start z := by
  exact skip (x:=x) rfl e

theorem send_correct (h : waiting x p) : unary ports p (sendWord f) = start (f x) := by
  have a := h.after clear_tags
  have b := a.after (polar_tags false)
  have c := b.after (polar_tags true)
  have r {y : Word} (q : Live Small) (u : waiting x q) (m : f x = y) : solo ports (turn f y) q = Revival.full :=
    by rw [←m,ready u]
  simp only [sendWord,unary]
  rcases word_eq (f x) with e|e|e|e
  · rw [r _ h e,zero,never (x:=x) (by rw [e]; decide),rest_zero,
      never (x:=x) (by rw [e]; decide),rest_zero,never (x:=x) (by rw [e]; decide),e]
  · rw [skip h.self (by rw [e]; decide),r _ a e,firstBit,
      never (x:=x) (by rw [e]; decide),rest_first,never (x:=x) (by rw [e]; decide),e]
  · rw [skip h.self (by rw [e]; decide),skip a.self (by rw [e]; decide),r _ b e,secondBit,
      never (x:=x) (by rw [e]; decide),e]
  rw [skip h.self (by rw [e]; decide),skip a.self (by rw [e]; decide),skip b.self (by rw [e]; decide),
    r _ c e,all,e]

theorem specification : Valid (circuit f) ∧ earlyOnly (circuit f) ∧ (circuit f).length = 11 := by
  simp [circuit,checkBits,sendWord,Valid,Legal,earlyOnly,compareBit,turn,clear,polar,issue,empty,full]
  grind

theorem universal : finish ports (bitPool (start x)) (circuit f) = bitPool (start (f x)) := by
  rw [early_unary specification.2.1]
  exact congrArg bitPool (send_correct (f:=f) (p:=tagged x) (x:=x) (fun _ => owner))

end TwoBit

end Pinwheel.Collective.Flow
