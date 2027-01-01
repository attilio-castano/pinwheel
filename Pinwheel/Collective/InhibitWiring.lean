import Pinwheel.Collective.InhibitTable

/-! Connect one shared data bus to local detector contacts and a common strobe. -/
namespace Pinwheel.Collective.Inhibit

open Program.StreamingReady Pipeline Cycle Sink

variable {ι : Type} {a t n j : Nat}

structure Command (ι : Type) where
  data : Bool
  enable : Bool
  offer : ι → Bool
  drop : ι → Bool

abbrev Group (ι : Type) := List ι
abbrev States (ι : Type) := ι → Mode

def listens (u : Command ι) (s : States ι) (i : ι) := u.data && !muted (s i)
def speaks (u : Command ι) (i : ι) := u.enable && u.offer i
def present (g : Group ι) (u : Command ι) (s : States ι) := g.any (listens u s)
def yes (g : Group ι) (u : Command ι) (s : States ι) :=
  g.any (fun i => listens u s i && speaks u i)
def other (g : Group ι) (u : Command ι) (s : States ι) :=
  g.any (fun i => listens u s i && !speaks u i)
def next (g : Group ι) (u : Command ι) (s : States ι) : States ι :=
  fun i => update (s i) (present g u s) (yes g u s) (u.drop i)

structure Port (a : Nat) where
  image : Program
  run : Execution a image

structure Board (a : Nat) (ι : Type) where
  r : ι → Port a
  d : ι → Port a

def bus (b : Board a ι) (g : Group ι) (t : Nat) := g.any (fun i => out (b.r i).run t)

def strobe (u : Command ι) (j : Nat) := u.data && ((j == 0 && u.enable) || j == 1)

open SelfClock (raw)

/-- The contact on a private line can be arbitrary outside the five specified
ticks. The strobe, bus and detector outputs are combined at the raw input
to each sampler. All three signals are active-low except the strobe. -/
structure Linked (b : Board a ι) (g : Group ι) (t : Nat) (u : Command ι)
    (incoming : Nat → Bool) : Prop where
  contact : ∀ i ∈ g, ∀ j < 12, ∃ pull : Bool,
    (j = 0 → pull = !u.offer i) ∧
    (j = 1 → pull = false) ∧
    (j = 4 → pull = u.drop i) ∧
    (j = 5 ∨ j = 6 → pull = false) ∧
    ((b.r i).run.input (t+j)).rawInputs =
      raw (!(pull || out (b.d i).run (t+j))) (strobe u j) ∧
    ((b.d i).run.input (t+j)).rawInputs =
      raw (!(pull || out (b.d i).run (t+j))) (!incoming (t+j))

abbrev Wired (b : Board a ι) (g : Group ι) (t : Nat) (u : Command ι) :=
  Linked b g t u (bus b g)

variable {b : Board a ι} {g : Group ι} {s : States ι} {u : Command ι} {i : ι}
  {incoming : Nat → Bool}

theorem Linked.listen (z : Linked b g t u incoming)
    (key : i ∈ g) (start : On detector (b.d i).run t (point (s i)) n) (j : Nat) (lt : j < 12) :
    relay.matchAt (b.r i).run (t+j) =
      sense (listen (listens u s i) (speaks u i) j) (out (b.r i).run (t+j)) := by
  obtain ⟨y,a₀,a₁,_,_,pins,_⟩ := z.contact i key j lt
  unfold Profile.matchAt
  rw [pins,high]
  by_cases e : j = 0
  · subst j
    rw [a₀ rfl,Nat.add_zero,(head_pins start).1]
    simp [Inhibit.listen,strobe,sense,listens,speaks,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm]
  by_cases neq : j = 1
  · subst j
    rw [a₁ rfl,(head_pins start).2]
    simp [Inhibit.listen,strobe,sense,listens]
  simp [Inhibit.listen,strobe,sense,show (j == 0) = false by simp [e],
    show (j == 1) = false by simp [neq]]

def level (g : Group ι) (u : Command ι) (s : States ι) (j : Nat) :=
  (compareAt (present g u s) (yes g u s) (other g u s) false j).gate

theorem resolved (g : Group ι) (u : Command ι) (s : States ι) (j : Nat) :
    g.any (fun i => pulse (listens u s i) (speaks u i) j) = level g u s j := by
  apply Bool.eq_iff_iff.mpr
  simp [level,pulse,compareAt,present,yes,other]
  grind

theorem shared (trace : ∀ i ∈ g, ∀ j < 12, out (b.r i).run (t+j) =
    pulse (listens u s i) (speaks u i) j) :
    ∀ j < 12, bus b g (t+j) = level g u s j := by
  intro j lt
  rw [←resolved]
  apply Bool.eq_iff_iff.mpr
  simp [bus]
  grind

theorem Linked.compare {v : Command ι} (z : Linked b g t u incoming)
    (pulseOn : ∀ j < 12, incoming (t+j) = level g v s j)
    (i : ι) (key : i ∈ g) (j : Nat) (lt : j < 12) :
    detector.matchAt (b.d i).run (t+j) =
      sense (compareAt (present g v s) (yes g v s) (other g v s) (u.drop i) j)
        (out (b.d i).run (t+j)) := by
  obtain ⟨y,_,_,a₄,a₅,_,pins⟩ := z.contact i key j lt
  unfold Profile.matchAt
  rw [pins,low,pulseOn j lt]
  apply Bool.eq_iff_iff.mpr
  simp [level,sense,compareAt]
  grind

end Pinwheel.Collective.Inhibit
