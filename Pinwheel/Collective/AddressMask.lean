import Pinwheel.Collective.AddressLookup

/-! A veto across consecutive addresses, including one address.
Combine independently delayed owners on one passive line. -/
namespace Pinwheel.Collective.Address

open Classical Program.StreamingReady Pipeline Skew Team
open Strobe hiding hits
open Options (hits)
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

variable {left right : Line} {cell : Cell}

def outside (a b : Nat) : Line := fun j => j < a ∨ b ≤ j

theorem Table.and (l : Table x u e n left) (r : Table y u e n right) :
    Table (together x y) u e n (together left right) := by
  intro j le i lo hi
  exact and_congr (l _ le i lo hi) (r _ le i lo hi)

theorem gap (u : Fin 256) (e : Nat) (lt : a < b) :
    after u e a + stride u ≤ after u e b := by
  unfold after
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _

theorem interval (mask : Mirror.Blocked x f t)
    (side : f ≤ after u e a+4 ∧ after u e a+7 < f+stride u)
    (endAt : after u e b+7 ≤ t+stride u ∧ t < after u e b+4) :
    Table x u e n (outside a b) := by
  obtain ⟨lag,drive⟩ := mask
  intro j le i lo hi
  rw [drive,outside]
  have := lag.prior i
  have := lag.now i
  constructor
  · rintro (early | late)
    · left
      apply Nat.lt_of_not_ge
      intro h
      have g := Nat.add_le_add_left (Nat.mul_le_mul_left (stride u) h) e
      unfold after at *
      omega
    right
    apply Nat.le_of_not_gt
    intro lt
    have := gap u e lt
    omega
  rintro (lt|le)
  · left
    have := gap u e lt
    omega
  right
  have g := Nat.add_le_add_left (Nat.mul_le_mul_left (stride u) le) e
  unfold after at *
  omega

def Approves (a : Nat) (veto : Prop) : Line := fun j => j = a → ¬ veto

/-- Every owner uses the same command and program, even in abstention. -/
structure Owner (h : Execution bus p) (u : Fin 256) (e a : Nat) (veto : Prop) : Prop where
  send : ∃ f, Alternate.Timed h voteCell f 0 ∧
    (veto → f = after u e a+4) ∧ (¬veto → f+5 ≤ e)

variable {deny : Prop}

theorem single (owner : Owner h u e a deny) (v : Fin 3) (lag : Lag) :
    Table (quietPin h v lag) u e n (Approves a deny) := by
  obtain ⟨f,go,on,off⟩ := owner.send
  have solid : Mirror.Solid voteCell 3 :=
    ⟨by decide,rfl,rfl,rfl,rfl,by decide,by decide +kernel⟩
  have bar : Mirror.Blocked (quietPin h v lag) f (f+3) := solid.line go v lag
  intro j le i lo hi
  by_cases bad : deny
  · have g := on bad
    have r : 4 ≤ stride u := by unfold stride; omega
    have l : after u e (a+1) = after u e a+stride u := by
      unfold after
      rw [Nat.mul_succ,Nat.add_assoc]
    rw [interval (a := a) (b := a+1) bar (by omega) (by omega) j le i lo hi,Approves,outside]
    exact ⟨by rintro (lt|gt) eq <;> omega,
      fun h => by have : j ≠ a := fun eq => h eq bad; omega⟩
  exact iff_of_true (bar.blank (off bad) (by unfold after at lo; omega)) (fun _ => bad)

theorem all {A : Type} {lines entries : A → Line}
    (owners : ∀ a, Table (lines a) u e n (entries a)) :
    Table (fun i => ∀ a, lines a i) u e n (fun j => ∀ a, entries a j) := by
  intro j fit i lo hi
  exact forall_congr' fun a => owners a j fit i lo hi

end Pinwheel.Collective.Address
