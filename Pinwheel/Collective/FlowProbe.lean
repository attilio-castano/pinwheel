import Pinwheel.Collective.FlowPhysical
import Pinwheel.Collective.FlowVote

/-! Read a final predicate of the ready sites with a single RX bit.
The probe leaves all holds unchanged. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {w : List (Action ι)}
  {t : Nat} {q : ι → Bool} {s : Pool ι}

def probe (q : ι → Bool) := issue false false ⟨q,fun _ => false⟩
def ask (w : List (Action ι)) (q : ι → Bool) := w ++ [probe q]

def finalMask (atTick j : Nat) : Pair :=
  if j = atTick then ⟨true,false⟩ else empty

def residual (g : List ι) (w : List (Action ι)) (q : ι → Bool) :=
  any g (finish g (forget initial) w) q

theorem ask_valid (h : Valid w) : Valid (ask w q) := by
  rw [ask,valid_append,valid_cons]
  exact ⟨h,.inl rfl,by simp [Valid]⟩

theorem inspect : finish g s (ask w q) = finish g s w := by
  rw [ask,finish_append,finish_cons]
  change step _ _ _ = _
  funext i
  simp [probe,change,effect]

theorem sample_last (xs : List Pair) (y : Pair) (t : Nat) :
    total (finalMask (t+12*xs.length)) t (xs ++ [y]) = xs.length+y.left.toNat := by
  induction xs generalizing t
  · simp [total,finalMask,meets]
  rename_i x xs ih
  rw [List.cons_append,total,List.length_cons]
  have e : t+12*(xs.length+1) = t+12+12*xs.length := by omega
  rw [e,ih]
  have k : finalMask (t+12+12*xs.length) t = empty := if_neg (by omega)
  rw [k]
  simp [meets,empty]
  omega

theorem address : total (finalMask (t+12*w.length)) t (run g (forget initial) (ask w q)).words =
    w.length + (residual g w q).toNat := by
  rw [ask,compose,append]
  dsimp only
  rw [run,run]
  dsimp only
  rw [←size g (forget initial) w,sample_last]
  rw [probe,early_vote]
  rfl

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (Board Dates)
open Cadence (Sample)

variable {a c : Nat} {b : Board a ι}
  {p : Program} {h : Execution a p} {p' : Program} {rx : Execution c p'}

structure Readout (b : Board a ι) (h : Execution a p) (rx : Execution c p')
    (g : List ι) (t : Nat) (w : List (Action ι)) (q : ι → Bool) : Prop where
  connected : Given b g t (ask w q)
  clear : Clear b g (stop t (ask w q).length) (ask w q).length
  still : Still b g (stop t (ask w q).length) (ask w q).length
  meter : CounterAt b g h (finalMask (t+12*w.length)) t (ask w q)
  policy : Policy h rx t (ask w q).length (fun n => n = w.length+1)

theorem readout {y : Bool} (ok : Valid w) (e : residual g w q = y) (r : Readout b h rx g t w q) :
    Sample rx (t+1) (stamp t (w.length+1) (w.length+y.toNat)) (y = true) := by
  have m := (physical (ask_valid ok) r.connected r.clear r.still r.meter r.policy).2.2
  rw [address,e] at m
  simpa [ask] using m

end Pinwheel.Collective.Flow
