import Pinwheel.Collective.SevenEchoWindow

/-! Only the START counts depend on the proposals. Require two
contacts and derive turning the first result into the next vote. -/
namespace Pinwheel.Collective.Seven

namespace Echo
open Program.StreamingReady

variable {I : Type} {side : I → Side} {bad x jam : I → Bool} {d : Bool}
  {a f t l r u : Nat} {k : Fin 256} {raw : BitVec 2}

structure Group (a : Nat) (k : Fin 256) (side : I → Side) (bad x : I → Bool) where
  run : ∀ i, bad i = false → Run a k

namespace Group

variable (g : Group a k side bad x)

def buses : Buses side bad := ⟨fun i hi t => ((g.run i hi).state t).pins⟩

def rawAt (i : I) (hi : bad i = false) (t : Nat) := ((g.run i hi).input t).rawInputs

def first (k : Fin 256) (f : Nat) := f+2+k.val

/-- In the first window, the adversary has one common action at
each of its outputs. In the second, it can even appear differently
at each receiver. No behavior is required at other times. -/
structure Linked (f : Nat) (jam : I → Bool) : Prop where
  start : ∀ i hi, Start (g.run i hi) f (x i)
  initial : ∀ i hi, Contact g.buses (f+2) (first k f) jam (g.rawAt i hi (first k f))
  echo : ∀ i hi, ∃ later,
    Contact g.buses (first k f+5) (second k (first k f)) later (g.rawAt i hi (second k (first k f)))
  quiet : ∀ i hi, Quiet (g.run i hi) (first k f+3) (deadline k (first k f))

variable {g}

theorem Linked.inputs (ok : Linked g f jam) : Window g.buses (f+2) (first k f) x := by
  exact fun i hi _ lo bound => (ok.start i hi).initial lo bound

theorem Linked.prepare (ok : Linked g f jam) (i : I) (hi : bad i = false) :
    Poll (g.run i hi) (first k f) (choice (x i)) := by
  exact (ok.start i hi).entry.poll (by cases x i <;> decide)

theorem Linked.announce (ok : Linked g f jam)
    (right : d = true ↔ Both side (value bad x jam)) :
    (∀ i hi, sees (g.run i hi) (first k f) = d) ∧
      Window g.buses (first k f+5) (second k (first k f)) (fun _ => d) := by
  have shared : ∀ i hi, sees (g.run i hi) (first k f) = d :=
    fun i hi => Bool.eq_iff_iff.mpr ((ok.inputs.read (ok.initial i hi)).trans right.symm)
  refine ⟨shared, ?_⟩
  intro i hi tick left bound
  rw [← shared i hi]
  exact (ok.prepare i hi).publish left bound fun j lo k' =>
    ok.quiet i hi j lo (by unfold deadline; omega)

theorem Linked.finish (ok : Linked g f jam) (split : Split side bad) :
    ∃ d, (d = true ↔ Both side (value bad x jam)) ∧ Valid bad x d ∧
      Window g.buses (first k f+5) (second k (first k f)) (fun _ => d) ∧
      ∀ i hi, Terminal ((g.run i hi).state (deadline k (first k f))) d := by
  classical
  let d := decide (Both side (value bad x jam))
  have right : d = true ↔ Both side (value bad x jam) := by simp [d]
  have good : Valid bad x d := split.valid (fun i h => by simp [value, h]) right
  obtain ⟨shared, window⟩ := ok.announce right
  refine ⟨d, right, good, window, ?_⟩
  intro i hi
  obtain ⟨later, tap⟩ := ok.echo i hi
  have copied := window.copy split tap
  rw [← shared i hi]
  exact (ok.prepare i hi).finish (copied.trans (shared i hi).symm) (Nat.le_refl _) (ok.quiet i hi)

end Group

end Echo

end Pinwheel.Collective.Seven
