import Pinwheel.Collective.TeamGate

/-! Each private bit moves one four-tick pulse. Multiple offers
for the same role drive the same passive net. -/
namespace Pinwheel.Collective.Team

open Classical Program.StreamingReady Pipeline Skew
open Strobe hiding hits
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}
open Options (hits)
variable {ok : Prop}
def voteCell : Cell := {lowPins := Mirror.shade, highPins := Mirror.shade}

structure Volunteer where
  plan : Nat
  role : Nat
  active : Prop

def Covers (vote : Volunteer) (i j : Nat) :=
  vote.plan = i ∧ vote.role = j ∧ vote.active

def Filled (vs : List Volunteer) (i j : Nat) := ∃ vote ∈ vs, Covers vote i j
def Full (vs : List Volunteer) (q i : Nat) := ∀ j, j < q → Filled vs i j

def slot (t : Nat) (u : Fin 256) (i j : Nat) := atPlan t u i + 3*j

def Sends (h : Execution bus p) (t : Nat) (u : Fin 256) (vote : Volunteer) :=
  ∃ f, Alternate.Timed h voteCell f 0 ∧
    (vote.active → f+1 = slot t u vote.plan vote.role) ∧
    (¬vote.active → f+5 ≤ t)

def Drive (x : Line) (t : Nat) (u : Fin 256) (vote : Volunteer) :=
  ∃ f, Mirror.Blocked x f (f+3) ∧
    (vote.active → f+1 = slot t u vote.plan vote.role) ∧
    (¬vote.active → f+5 ≤ t)

variable {vote : Volunteer} {vs : List Volunteer}

theorem Sends.drive (go : Sends h t u vote) (v : Fin 3) (lag : Lag) :
    Drive (quietPin h v lag) t u vote := by
  obtain ⟨f,timed,yes,no⟩ := go
  have solid : Mirror.Solid voteCell 3 :=
    ⟨by decide,rfl,rfl,rfl,rfl,by decide,by decide +kernel⟩
  exact ⟨f,solid.line timed v lag,yes,no⟩

theorem separate (lt : i < j) (t : Nat) (u : Fin 256) :
    atPlan t u i + period u ≤ atPlan t u j := by
  rw [← atPlan.next]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ lt) _

theorem Drive.low (on : Drive x t u vote) (ok : Covers vote i j)
    (lo : slot t u i j ≤ s) (hi : s ≤ slot t u i j+2) : ¬ x s := by
  obtain ⟨f,⟨lag,level⟩,yes,_⟩ := on
  obtain ⟨rfl,rfl,hit⟩ := ok
  rw [level]
  have := yes hit
  have := lag.prior s
  have := lag.now s
  omega

theorem Drive.openAt (on : Drive x t u vote) (grid : u.val = 3*q)
    (inRange : vote.role < q) (lt : j < q) (no : ¬Covers vote i j) :
    x (slot t u i j+1) := by
  obtain ⟨f,bar,yes,past⟩ := on
  by_cases live : vote.active
  · have start := yes live
    obtain ⟨lag,level⟩ := bar
    rw [level]
    have := lag.prior (slot t u i j+1)
    have := lag.now (slot t u i j+1)
    have eq : vote.plan = i → vote.role ≠ j := fun a b => no ⟨a,b,live⟩
    unfold slot at *
    rcases Nat.lt_trichotomy vote.plan i with lower|same|higher
    · have sep := separate lower t u
      unfold period at sep
      omega
    · have diff := eq same
      rw [same] at start
      omega
    have sep := separate higher t u
    unfold period at sep
    omega
  exact bar.blank (by have := past live; omega) (by unfold slot atPlan; omega)

theorem Drive.tail (on : Drive x t u vote) (grid : u.val = 3*q)
    (role : vote.role < q) (row : vote.plan < n)
    (after : atPlan t u n ≤ i) : x i := by
  obtain ⟨f,bar,yes,past⟩ := on
  by_cases live : vote.active
  · have sep := separate row t u
    unfold period at sep
    have start := yes live
    unfold slot at start
    exact bar.blank (t := atPlan t u n) (by omega) after
  exact bar.blank (t := t) (by have := past live; omega) (by unfold atPlan at after; omega)

end Pinwheel.Collective.Team
