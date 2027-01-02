import Pinwheel.Collective.FlowContact
import Pinwheel.Collective.DuplexPacket

/-! Allow observations of availability after any continuation of public pulses.
The private self-drive waveform itself is deliberately outside this interface. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {u : Action ι} {s v : Phase}
  {f c d : Pair}

structure Contact where
  answer : Pair
  keep : Pair
  listen : Pair

def follow (s : Phase) : List Contact → Phase
  | [] => s
  | x::xs => follow (update s x.answer x.keep x.listen) xs

def Safe (x : Contact) := ordered x.answer x.keep = true

def release : Contact := ⟨empty,⟨true,false⟩,empty⟩
def cross : Contact := ⟨⟨false,true⟩,empty,empty⟩

/-- The only nontrivial identification for arbitrary continuations. -/
def reduce : Phase → Phase
  | .b7 => .b6
  | s => s

theorem after (h : reduce s = reduce v) (f c d : Pair) :
    reduce (update s f c d) = reduce (update v f c d) := by
  cases s <;> cases v <;> grind [reduce,update]

theorem four (s v : Phase) :
    (∀ w, off (follow s w) = off (follow v w)) ↔ reduce s = reduce v := by
  constructor
  · intro h
    have a := h []
    have b := h [release]
    have d := h [cross]
    cases s <;> cases v <;> first | rfl | contradiction
  intro h w
  induction w generalizing s v
  · cases s <;> cases v <;> first | rfl | contradiction
  rename_i x xs ih
  exact ih _ _ (after h x.answer x.keep x.listen)

theorem three (s v : Phase) :
    (∀ w, (∀ x ∈ w, Safe x) → off (follow s w) = off (follow v w)) ↔ hold s = hold v := by
  constructor
  · intro h
    have a := h [] (by simp)
    have b := h [release] (by simp [Safe,release,ordered])
    cases s <;> cases v <;> first | rfl | contradiction
  intro h w
  induction w generalizing s v
  · intro _; cases s <;> cases v <;> first | rfl | contradiction
  rename_i x xs ih
  intro e
  have r := (ordered_iff x.answer x.keep x.listen).mpr (e x List.mem_cons_self)
  apply ih _ _ _ (fun _ t => e _ (List.mem_cons_of_mem _ t))
  rw [r,r,h]

theorem two (s v : Phase) :
    (∀ w, (∀ x ∈ w, x.keep = full) → off (follow s w) = off (follow v w)) ↔ off s = off v := by
  constructor
  · exact fun h => h [] (by simp)
  intro h w
  induction w generalizing s v
  · exact fun _ => h
  rename_i x xs ih
  intro e
  apply ih _ _ _ (fun _ t => e _ (List.mem_cons_of_mem _ t))
  rw [e x List.mem_cons_self]
  generalize x.answer = f
  rcases f with ⟨a,b⟩
  cases s <;> cases v <;> first | rfl | contradiction | cases a <;> cases b <;> rfl

/-! A two-site distinguishing experiment. The first port supplies the same
sequence in both runs. The second changes only its private listening times. -/

def stimulus (pulse : Offer) (taps marks : Pair) : Action Bool :=
  ⟨fun i => if i then .silent else pulse,fun i => if i then taps else empty,marks⟩

def history (x : Bool) :=
  [stimulus .right ⟨false,x⟩ full,
   stimulus .left ⟨!x,false⟩ full,
   rest ⟨true,false⟩,
   stimulus .left ⟨x,false⟩ full]

def suffix : List (Action Bool) :=
  [stimulus .right empty empty,⟨fun i => if i then .left else .silent,fun _ => empty,full⟩]

def before (x : Bool) := play [false,true] initial (history x)

def same (a b : Summary Bool) (i : Bool) :=
  hold (a.finish i) = hold (b.finish i) ∧ a.relayHits i = b.relayHits i ∧
    a.detectorHits i = b.detectorHits i

def last (x : Bool) := play [false,true] (before x).finish suffix

theorem hidden :
    (before false).words = (before true).words ∧
    same (before false) (before true) false ∧ same (before false) (before true) true ∧
    (before false).finish true = .a5 ∧ (before true).finish true = .a4 ∧
    (last false).words = [⟨false,true⟩,empty] ∧
    (last true).words = [⟨false,true⟩,⟨true,false⟩] := by
  unfold same
  decide +kernel

end Pinwheel.Collective.Flow
