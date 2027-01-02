import Pinwheel.Collective.DuplexPulse
import Pinwheel.Collective.FlowReturnAdapter

/-! Exactly when the imported pulse has the waveform of a genuine B vote. -/
namespace Pinwheel.Collective.Flow.Return

open Line

variable {d u c b w x j k n t a : Nat} {g : Nat → Nat → Prop}
variable {hit : Bool} {lag : Nat → Nat}
open Program.StreamingReady Pipeline Signal
variable {f i s : Nat} {p : Program} {h : Execution a p}
variable {δ : Nat} {m v : Duplex.Pair}

def addB (v : Duplex.Pair) (yes : Bool) : Duplex.Pair := ⟨v.left,v.right || yes⟩

def insert (x t : Nat) := decide (5+x ≤ t ∧ t < 7+x)

def Preserves (m : Duplex.Pair) (x : Nat) : Prop :=
  ∀ (v : Duplex.Pair) (j : Nat), j < 12 →
    (Duplex.gate v m j || insert x j) = Duplex.gate (addB v true) m j

def overlay (h : Execution a p) (f δ i j : Nat) : Bool :=
  (h.state (f+2+(12*i+j)-δ)).pins.enabled[0]

theorem onTime (h : m.left ∧ m.right) : Preserves m 0 := by
  intro v j _
  simp [insert,Duplex.gate,Duplex.marker,addB,h.1,h.2]
  grind

theorem delayed : Preserves m 1 := by
  intro v j _
  simp [insert,Duplex.gate,Duplex.marker,addB]
  grind

theorem exactOverlay :
    Preserves m x ↔ x=1 ∨ x=0 ∧ m.left ∧ m.right := by
  constructor
  · intro p
    have a := p ⟨false,false⟩ 5 (by decide)
    have b := p ⟨false,false⟩ 6 (by decide)
    have e := p ⟨false,false⟩ 7 (by decide)
    simp [insert,addB,Duplex.gate,Duplex.marker] at a b e
    grind
  rintro (rfl|⟨rfl,y⟩)
  · exact delayed
  exact onTime y

theorem same (y : Preserves m x) (e : x ≤ 1) (small : j < 12) :
    (Duplex.gate v m j || decide (12*k+5+x ≤ 12*i+j ∧ 12*i+j < 12*k+7+x)) =
      Duplex.gate (addB v (i == k)) m j := by
  by_cases q : i=k
  · subst i
    have t : (12*k+5+x ≤ 12*k+j ∧ 12*k+j < 12*k+7+x) ↔ (5+x ≤ j ∧ j < 7+x) := by omega
    simpa [t,insert] using y v j small
  have z : ¬(12*k+5+x ≤ 12*i+j ∧ 12*i+j < 12*k+7+x) := by omega
  simp [z,show (i == k) = false by simp [q],addB]

theorem Adapter.exact (inst : Adapter hit h f) (r : Reads hit d n u c w g k)
    (l : ∀ j, lag j ≤ c) (margin : c+δ ≤ 1)
    (wire : Wired h d n u w g lag (f+2) (12*k+lag k))
    (quiet : ∀ t ≥ f+2+(12*k+lag k)+5+2, (h.input t).command ≠ 3)
    (keep : i=k → m.left ∧ m.right) (small : j < 12) :
    (Duplex.gate v m j || overlay h f δ i j) =
      Duplex.gate (addB v (i == k)) m j := by
  have z := inst.pulse r l (by omega) wire
  have e := l k
  have y : overlay h f δ i j = decide
      (12*k+5+(lag k+δ) ≤ 12*i+j ∧ 12*i+j < 12*k+7+(lag k+δ)) := by
    rw [overlay,z.observe inst.idle quiet (by omega)]
    split
    · rw [decide_eq_true (by omega)]
      simp [Signal.active]
    rw [decide_eq_false (by omega)]
    simp
  rw [y]
  by_cases a : i=k
  · apply same _ (by omega) small
    apply exactOverlay.mpr
    rcases (by omega : lag k+δ=1 ∨ lag k+δ=0) with v|v
    · exact Or.inl v
    exact Or.inr ⟨v,keep a⟩
  have z0 : ¬(12*k+5+(lag k+δ) ≤ 12*i+j ∧ 12*i+j < 12*k+7+(lag k+δ)) := by omega
  simp [z0,show (i == k) = false by simp [a],addB]

end Pinwheel.Collective.Flow.Return
