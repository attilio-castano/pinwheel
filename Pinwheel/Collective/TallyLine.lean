import Pinwheel.Collective.TallySend
import Pinwheel.Collective.MeterStream

/-! A collective low asserts either observer's only predicate. -/
namespace Pinwheel.Collective.Tally

open Histogram Program.StreamingReady Pipeline

variable {a f t n i j : Nat} {p : Program} {h : Execution a p}
variable {w : List Mask} {u : List Bool} {xs : List Slot}
open Cycle (Profile hits act)
open Feedback.Drain (Fell)
open Strobe (Chip)

variable {I : Type} {party : I → Chip a} {lists : I → List Slot} {r : Fin 256}

def guard (r : Fin 256) : Profile := ⟨0,r,1,0⟩

def Line (party : I → Chip a) (h : Execution a p) (f : Nat) :=
  ∀ i, f+2 ≤ i → ((h.input i).rawInputs[0] = false ↔
    ∃ m, ((party m).run.state i).pins.enabled[0] = true)

structure Network (party : I → Chip a) (lists : I → List Slot) (w : List Mask)
    (f t : Nat) (xs : List Slot) : Prop where
  participant : Nonempty I
  joint : Joint xs lists
  send : ∀ m, Send (party m).run f t (payload w (lists m))

theorem matchLow (r : Fin 256) (h : Execution a p) (i : Nat) :
    (guard r).matchAt h i = true ↔ (h.input i).rawInputs[0] = false := by
  have checked : ∀ v : BitVec 2, (Guard.mk 1 0 .unbounded).matches v = true ↔ v[0] = false := by
    decide
  exact checked _

theorem sink (b : Bool) : (drive b).enabled[0] = b := by
  cases b <;> rfl

theorem Network.lead (q : Network party lists w f t xs) : f+3 ≤ t := by
  obtain ⟨m⟩ := q.participant
  exact (q.send m).feed.lead

theorem Network.line (q : Network party lists w f t xs) :
    Overlay (scan w xs) (fun m => emit (payload w (lists m))) := by
  rw [← rawOf]
  exact (q.joint.expandAll w).emitAll

theorem Network.before (q : Network party lists w f t xs) (link : Line party h f)
    (lo : f+2 ≤ i) (hi : i < t) : (guard r).matchAt h i = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [matchLow,link i lo] at bad
  obtain ⟨m,yes⟩ := bad
  rw [(q.send m).before lo hi,sink] at yes
  contradiction

theorem Network.during (q : Network party lists w f t xs) (link : Line party h f) :
    Meter.Reads (guard r) h t (scan w xs) := by
  intro i hi
  have := q.lead
  apply Bool.eq_iff_iff.mpr
  rw [matchLow,link _ (by omega),q.line.get hi]
  have len (m : I) : i < (emit (payload w (lists m))).length := by
    have sz := q.line.length m
    omega
  simp only [fun m => (q.send m).during (len m),sink]

theorem Network.after (q : Network party lists w f t xs) (link : Line party h f)
    (lo : t+(scan w xs).length ≤ i) : (guard r).matchAt h i := by
  have := q.lead
  rw [matchLow,link _ (by omega)]
  obtain ⟨m⟩ := q.participant
  have len := q.line.length m
  refine ⟨m,?_⟩
  rw [(q.send m).after (by rwa [len]),sink]

theorem Network.pay (q : Network party lists w f t xs) (link : Line party h f)
    (cfg : Meter.Start (guard r) h f (hits (guard r).stride 0 (scan w xs)+n))
    (pos : 0 < n) (reset : act (guard r).stride (scan w xs) 0 = 0) :
    Fell h (t+4*(w.length+1)*xs.length+(guard r).stride*n) := by
  have := q.lead
  rw [← (accumulated w xs).2.2.2.2]
  exact cfg.pay pos rfl (by omega) (fun _ => q.before link) (q.during link) reset
    (fun _ => q.after link)

end Pinwheel.Collective.Tally
