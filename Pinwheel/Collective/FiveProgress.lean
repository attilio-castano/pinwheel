import Pinwheel.Collective.FiveCorners

/-! The only distinction to retain between unequal prices is whether a
positive amount of slack has already been spent. -/
namespace Pinwheel.Collective.Five

open Colors

structure State where
  atSlot : View Nat
  spent : Bool

def initial : State := ⟨fun _ _ => 1,false⟩

instance (p : Machine) (i j : Nat) (s t : Bool) : Decidable (exactStep p i j s t) := by
  unfold exactStep
  infer_instance

def change (p : Machine) (x : State) (g : Test) : State where
  atSlot s i := p.next (x.atSlot s i) (level g s i)
  spent := x.spent || !decide (exactStep p (x.atSlot true none) (x.atSlot false none)
    (level g true none) (level g false none))

def eligible (p : Machine) (x : State) (g : Test) :=
  live p (x.atSlot true none) (x.atSlot false none) (level g true none) (level g false none) ∧
  ∀ i : Slot,
    tight p (x.atSlot true none) (x.atSlot true (some i)) (level g true none) (level g true (some i)) ∧
    tight p (x.atSlot false (some i)) (x.atSlot false none) (level g false (some i)) (level g false none)

def remaining (p : Machine) (x : State) (g : Test) (q : View Nat) : View Nat :=
  fun s i => q s i - p.bill (x.atSlot s i) (level g s i)

structure Threat (p : Machine) (x : State) (w : List Test) (q : View Nat) : Prop where
  runs : ∀ s i, Path p (x.atSlot s i) (trace w s i) (q s i)
  eqHigh : ∀ i, q true (some i) + p.bound (x.atSlot true none) (x.atSlot true (some i)) =
    q true none + 4
  eqLow : ∀ i, q false none + p.bound (x.atSlot false (some i)) (x.atSlot false none) =
    q false (some i) + 4
  gap : x.spent = true ∨
    q false none + p.bound (x.atSlot true none) (x.atSlot false none) < q true none + 4

open Feedback
variable {p : Machine} {g : Test} {w : List Test} {x y : State} {q : View Nat}

theorem Threat.work (bad : Threat p x (g::w) q) (s i) :
    Path p (x.atSlot s i) (level g s i :: trace w s i) (q s i) := by
  exact bad.runs _ _

theorem Threat.spent (bad : Threat p x (g::w) q) :
    let y := change p x g
    let f := remaining p x g q
    y.spent = true ∨ f false none + p.bound (y.atSlot true none) (y.atSlot false none) <
      f true none + 4 := by
  have hi := (bad.work true none).turn.1
  have lo := (bad.work false none).turn.1
  dsimp only [change,remaining]
  by_cases h : exactStep p (x.atSlot true none) (x.atSlot false none)
      (level g true none) (level g false none)
  · rcases bad.gap with yes | gap
    · exact Or.inl (by simp [yes])
    right
    unfold exactStep at h
    omega
  exact Or.inl (by simp [h])

theorem progress (ok : Sound p) (bad : Threat p x (g::w) q) :
    eligible p x g ∧ Threat p (change p x g) w (remaining p x g q) := by
  have high (i : Slot) := tied ok (bad.work true none) (bad.work true (some i))
    (ordered (fun t => highLevel t (some i)) (g::w)) (bad.eqHigh i)
  have low (i : Slot) := tied ok (bad.work false (some i)) (bad.work false none)
    (ordered (fun t => lowLevel t (some i)) (g::w)) (bad.eqLow i)
  have mid := stepLive ok (bad.work true none) (bad.work false none)
    (ordered endsLevel (g::w))
  exact ⟨⟨mid,fun i => ⟨(high i).1,(low i).1⟩⟩,fun s i => (bad.work s i).turn.2,
    fun i => (high i).2,fun i => (low i).2,bad.spent⟩

theorem finish {i c : Nat} (h : Path p i [] c) : i = 1 ∧ c = 0 := by
  cases h
  exact ⟨rfl,rfl⟩

def terminal (x : State) := x.spent = true ∧ ∀ s i, x.atSlot s i = 1

theorem halt (ok : Sound p) (bad : Threat p x [] q) : terminal x := by
  have ends (s i) := finish (bad.runs s i)
  refine ⟨?_,fun s i => (ends s i).1⟩
  rcases bad.gap with yes | gap
  · exact yes
  rw [(ends false none).1,(ends true none).1,(ends false none).2,(ends true none).2,ok.same] at gap
  omega

end Pinwheel.Collective.Five
