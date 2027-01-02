import Pinwheel.Collective.SevenRouted
import Pinwheel.Hardware.StreamingReady.Core

/-! A proposed expression, kept outside the chip. Reuse Guard.matches
by giving a currently noncanonical combination of fields meaning.
No change to the input bit of any existing instruction. -/
namespace Pinwheel.Collective.Seven.Route

open Program.StreamingReady
open Hardware (Values Expr)
open Hardware.StreamingReady

variable {a : Nat} {s : Values (Core.Register a)} {i : Values Core.Input}

def select : Core.E a 1 :=
  Core.both Core.stream (Core.both (.inv Core.highGuard) (.inv (.zero Core.guardMask)))

def candidate : Core.E a 1 := .mux select Core.waitReady Core.inputBit

def future (c : Cell) (g : Guard) := cellWord c 1 g false

theorem old {op : Instruction} (loaded : s .currentWord = encode op) :
    candidate.eval i s = Core.inputBit.eval i s := by
  have fields := encode_fields op
  suffices off : select.eval i s = 0 by rw [candidate,Expr.eval,off,if_neg (by decide)]
  simp only [select,Core.both,Core.highGuard,Core.guardMask,Core.stream,Core.field,
    Expr.eval,loaded,fields.operation,fields.guardMask,fields.highGuard]
  cases op <;> simp [operation,Instruction.guard,Instruction.hasHighGuard]
  rename_i cell g
  cases g <;> simp

theorem compare {c g} (loaded : s .currentWord = future c g) (on : g.mask ≠ 0#2) :
    candidate.eval i s = BitVec.ofBool (g.matches (s .stage2)) := by
  have fields : WordFields (future c g) c 1 g false := cellWord_fields ..
  have chosen : select.eval i s = 1 := by
    simp [select,Core.both,Core.highGuard,Core.guardMask,Core.stream,Core.field,
      Expr.eval,loaded,fields.operation,fields.guardMask,fields.highGuard,on]
  rw [candidate,Expr.eval,if_pos chosen]
  simp [Core.waitReady,Core.guardMask,Core.guardExpected,Core.field,Expr.eval,
    loaded,fields.guardMask,fields.guardExpected,Guard.matches]
  apply congrArg
  apply Bool.eq_iff_iff.mpr
  simp

theorem routed {c} (loaded : s .currentWord = future c {mask := 3}) :
    candidate.eval i s = BitVec.ofBool ((measure (s .stage2))[c.rxInput.val]) := by
  rw [compare loaded (by decide)]
  have ok : ∀ raw : BitVec 2, ∀ k : Fin 2,
      ({mask := 3} : Guard).matches raw = (measure raw)[k.val] := by decide +kernel
  rw [ok (s .stage2) c.rxInput]

theorem separate (c : Cell) (g : Guard) (nonzero : g.mask ≠ 0#2) (op : Instruction) :
    future c g ≠ encode op := by
  intro eq
  have fields : WordFields (future c g) c 1 g false := cellWord_fields ..
  rw [eq] at fields
  have output := encode_fields op
  have kind := output.operation.symm.trans fields.operation
  have high := output.highGuard.symm.trans fields.highGuard
  have mask := output.guardMask.symm.trans fields.guardMask
  cases op <;> simp [operation] at kind
  rename_i cell g'
  cases g' <;> simp [Instruction.guard,Instruction.hasHighGuard] at high mask
  exact nonzero mask.symm

end Pinwheel.Collective.Seven.Route
