import Pinwheel.Collective.SevenSplit

/-! A protocol theorem at the Ready transition boundary.
The wire hypothesis is needed on one edge only. Individual
honest taps may have different bounded propagation times. -/
namespace Pinwheel.Collective.Seven

open Program.StreamingReady

variable {I : Type} {a f u : Nat} {x bad : I → Bool} {side : I → Side}

structure Round (a : Nat) (side : I → Side) (bad x : I → Bool) where
  extra : Fin 256
  probe : I → Bool
  chip : ∀ i, bad i = false → Device a ⟨x i, probe i, extra⟩
  hostile : I → Nat → Bool
  delay : I → I → Nat

namespace Round

variable (r : Round a side bad x)

def sample (f : Nat) := f+2+r.extra.val

/-- Each tap sees an honest pre-edge enable or the arbitrary action
of the corresponding bad driver. Only output 0 goes to its bank.
A bad driver's effective action is common across receivers. -/
def tap (i : I) (t : Nat) (j : I) : Bool :=
  if good : bad j = false then
    ((r.chip j good).state (t-r.delay i j)).pins.enabled[0]
  else r.hostile j t

def votes (t : Nat) (j : I) : Bool :=
  if bad j then r.hostile j t else x j

structure Wired (f : Nat) : Prop where
  launch : ∀ i good, Start (r.chip i good) f
  settle : ∀ i j, bad i = false → bad j = false → r.delay i j ≤ r.extra.val
  contact : ∀ i good, Sample side (r.tap i (r.sample f))
    ((r.chip i good).input (r.sample f)).rawInputs

/-- The answer and a way for each honest participant to inspect it.
No host contention or inspection is needed to make the decision. -/
def Stores (f : Nat) (d : Bool) : Prop :=
  ∀ i good u, r.sample f + 5 ≤ u → NoRelease (r.chip i good) (r.sample f + 3) u →
    Local ((r.chip i good).state u) d ∧ (r.probe i = true →
      ((r.chip i good).state (r.sample f + 4)).pins.enabled[1] = d)

variable {r}

theorem Wired.drive (w : Wired r f) (i j : I) (hi : bad i = false) (hj : bad j = false) :
    let t := r.sample f - r.delay i j
    let pins := ((r.chip j hj).state t).pins
    pins.levels = 0 ∧ pins.enabled[0] = x j := by
  have within := w.settle i j hi hj
  dsimp only [sample]
  rw [(w.launch j hj).offer (by omega) (by dsimp only; omega)]
  have p := pins ⟨x j, r.probe j, r.extra⟩
  exact ⟨p.1, p.2.1⟩

theorem Wired.delivery (w : Wired r f) (i : I) (hi : bad i = false) :
    r.tap i (r.sample f) = r.votes (r.sample f) := by
  funext j
  by_cases hj : bad j = false
  · simpa [tap, votes, hj] using (w.drive i j hi hj).2
  have on : bad j = true := by cases h : bad j <;> simp_all
  simp [tap, votes, on]

theorem Wired.agree (w : Wired r f) (d : Bool)
    (right : d = true ↔ Both side (r.votes (r.sample f))) : Stores r f d := by
  intro i hi u after safe
  have sampleBits := w.contact i hi
  rw [w.delivery i hi] at sampleBits
  have hit : test.matches ((r.chip i hi).input (r.sample f)).rawInputs = d :=
    Bool.eq_iff_iff.mpr (sampleBits.read.trans right.symm)
  have start := w.launch i hi
  rw [← hit]
  refine ⟨(start.record (t := r.sample f) rfl after safe).2.2, ?_⟩
  exact fun p => (start.probe (t := r.sample f) rfl (fun j l k => safe j l (by omega)) p).2

theorem Wired.decision (w : Wired r f) (ok : Split side bad) :
    ∃ d, (d = true ↔ Both side (r.votes (r.sample f))) ∧ Valid bad x d ∧ Stores r f d := by
  classical
  let d := decide (Both side (r.votes (r.sample f)))
  have right : d = true ↔ Both side (r.votes (r.sample f)) := by simp [d]
  exact ⟨d, right, ok.valid (fun i hi => by simp [votes, hi]) right, w.agree d right⟩

/-- Seven unchanged devices. An optional arbitrary fault, any division
of honest proposals and a fixed local deadline. Each result is retained
independently of the future inputs of all the devices. -/
theorem survive {fault : Option Participant} {proposals : Participant → Bool}
    {c : Round a bank (failed fault) proposals}
    (w : Wired c f) (idle : ∀ i good, NoRelease (c.chip i good) (c.sample f+3) (c.sample f+5)) :
    ∃ d, (d = true ↔ Both bank (c.votes (c.sample f))) ∧ Valid (failed fault) proposals d ∧
      (∀ i good, Local ((c.chip i good).state (f+c.extra.val+7)) d) ∧ Stores c f d := by
  obtain ⟨d, pred, valid, stored⟩ := w.decision (seven fault)
  refine ⟨d, pred, valid, ?_, stored⟩
  intro i good
  rw [show f+c.extra.val+7 = c.sample f+5 by unfold sample; omega]
  exact (stored i good _ (Nat.le_refl _) (idle i good)).1

end Round

end Pinwheel.Collective.Seven
