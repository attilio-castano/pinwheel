import Pinwheel.Collective.SevenRecord

/-! What a coincidence test needs from its incidence relation.
No timing here. Drivers, wires and sample are active low. -/
namespace Pinwheel.Collective.Seven

open Program.StreamingReady

abbrev Participant := Fin 7
abbrev Side := Bool

def bank (i : Participant) : Side := decide (3 ≤ i.val)

/-- An arbitrary set of bad drivers satisfying two incidence conditions.
The all-good and one-fault cases below are separate specializations. -/
structure Split (side : I → Side) (bad : I → Bool) : Prop where
  witness : ∀ s, ∃ j, side j = s ∧ bad j = false
  clean : ∃ s, ∀ j, side j = s → bad j = false

variable {I : Type} {side : I → Side} {bad x : I → Bool} {answer : Bool}

/-- Wires are high when all connected contributors release. -/
def line (side : I → Side) (sink : I → Bool) (s : Side) : Prop :=
  ∃ i, side i = s ∧ sink i = true

def Both (side : I → Side) (sink : I → Bool) : Prop :=
  ∀ s, line side sink s

def Valid (bad x : I → Bool) (d : Bool) : Prop :=
  ∀ v : Bool, (∀ i, bad i = false → x i = v) → d = v

def pair (a b : Bool) : BitVec 2 :=
  (if a then 0 else 1) ||| (if b then 0 else 2)

def Sample (side : I → Side) (sink : I → Bool) (raw : BitVec 2) : Prop :=
  ∃ a b, (a = true ↔ line side sink false) ∧
    (b = true ↔ line side sink true) ∧ raw = pair a b

theorem predicate (a b : Bool) : test.matches (pair a b) = (a && b) := by
  cases a <;> cases b <;> decide +kernel

theorem Sample.read {raw} (ok : Sample side x raw) :
    test.matches raw = true ↔ Both side x := by
  obtain ⟨a, b, ha, hb, rfl⟩ := ok
  rw [predicate, Bool.and_eq_true, ha, hb]
  constructor
  · rintro ⟨left, right⟩ s
    cases s
    · exact left
    exact right
  exact fun q => ⟨q false, q true⟩

theorem Split.valid (ok : Split side bad) {sink : I → Bool}
    (real : ∀ i, bad i = false → sink i = x i)
    (pred : answer = true ↔ Both side sink) : Valid bad x answer := by
  intro v all
  cases v
  · obtain ⟨s, good⟩ := ok.clean
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j, onBus, low⟩ := pred.mp yes s
    have honest := good j onBus
    simp [real j honest, all j honest] at low
  apply pred.mpr
  intro s
  obtain ⟨j, onBus, honest⟩ := ok.witness s
  exact ⟨j, onBus, (real j honest).trans (all j honest)⟩

def failed (f : Option Participant) (i : Participant) := decide (f = some i)

theorem seven (f : Option Participant) : Split bank (failed f) := by
  constructor
  · intro s
    cases s
    · by_cases h : f = some 0
      · exact ⟨1, rfl, by simp [failed, h]⟩
      exact ⟨0, rfl, by simp [failed, h]⟩
    by_cases h : f = some 3
    · exact ⟨4, rfl, by simp [failed, h]⟩
    exact ⟨3, rfl, by simp [failed, h]⟩
  cases f
  · exact ⟨false, fun j _ => by simp [failed]⟩
  rename_i i
  refine ⟨!(bank i), ?_⟩
  intro j hj
  simp [failed]
  intro eq
  subst j
  cases bank i <;> simp_all

/-- Exact for the given AND of bank occupancies and direct proposal drives. -/
theorem criterion : Split side bad ↔
    ∀ (x sink : I → Bool) (d : Bool), (∀ i, bad i = false → sink i = x i) →
      (d = true ↔ Both side sink) → Valid bad x d := by
  constructor
  · exact fun ok _ _ _ real pred => ok.valid real pred
  intro sound
  classical
  constructor
  · let honest := fun i => !(bad i)
    have yes := sound (fun _ => true) honest (decide (Both side honest))
      (fun i h => by simp [honest, h]) (by simp) true (by simp)
    have cover : Both side honest := of_decide_eq_true yes
    intro s
    obtain ⟨i, eq, high⟩ := cover s
    exact ⟨i, eq, by simpa [honest] using high⟩
  have no := sound (fun _ => false) bad (decide (Both side bad))
    (fun _ h => h) (by simp) false (by simp)
  have hole : ¬Both side bad := of_decide_eq_false no
  unfold Both at hole
  obtain ⟨s, gap⟩ := Classical.not_forall.mp hole
  exact ⟨s, fun i eq => Bool.eq_false_iff.mpr fun sink => gap ⟨i, eq, sink⟩⟩

end Pinwheel.Collective.Seven
