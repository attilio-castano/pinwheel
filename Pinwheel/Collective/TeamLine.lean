import Pinwheel.Collective.TeamVote

/-! The resolution of any number of offers. Multiplicity and
local timing skew cannot change whether a role is filled. -/
namespace Pinwheel.Collective.Team

open Classical Program.StreamingReady Pipeline Skew
open Strobe hiding hits
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}
open Options (hits)
variable {ok : Prop}
variable {vote : Volunteer} {vs : List Volunteer}

inductive Bus (t : Nat) (u : Fin 256) (n q : Nat) : List Volunteer → Line → Prop
  | empty : Bus t u n q [] (fun _ => True)
  | add {a : Volunteer} {vs : List Volunteer} {x y : Line} :
      a.plan < n → a.role < q → Drive x t u a → Bus t u n q vs y →
      Bus t u n q (a::vs) (together x y)

def Linked (h : Execution bus p) (x y : Line) (t : Nat) :=
  ∀ i, t ≤ i+1 → (h.input i).rawInputs =
    Feedback.PairClock.pack (decide (x i)) (decide (y i))

theorem Bus.openAt (drive : Bus t u n q vs x) (grid : u.val = 3*q)
    (lt : j < q) (missing : ¬ Filled vs i j) : x (slot t u i j+1) := by
  induction drive
  · trivial
  rename_i a vs x y _ bound active _ ih
  exact ⟨active.openAt grid bound lt (fun on => missing ⟨a,.head _,on⟩),
    ih (fun ⟨v,m,w⟩ => missing ⟨v,.tail _ m,w⟩)⟩

theorem Bus.shut (drive : Bus t u n q vs x) (yes : Filled vs i j)
    (lo : slot t u i j ≤ s) (hi : s ≤ slot t u i j + 2) : ¬ x s := by
  induction drive
  · simp [Filled] at yes
  rename_i a vs x y _ _ active _ ih
  intro both
  obtain ⟨v,mem,on⟩ := yes
  rcases List.mem_cons.mp mem with rfl|more
  · exact active.low on lo hi both.1
  exact ih ⟨v,more,on⟩ both.2

theorem Bus.complete (drive : Bus t u n q vs x) (grid : u.val = 3*q)
    (yes : Full vs q i) (lo : atPlan t u i ≤ s) (hi : s < atPlan t u i + u.val) :
    ¬x s := by
  let j := (s-atPlan t u i)/3
  have fit : j < q := by dsimp [j]; omega
  exact drive.shut (yes _ fit) (by unfold slot; dsimp [j]; omega)
    (by unfold slot; dsimp [j]; omega)

theorem Bus.tail (drive : Bus t u n q vs x) (grid : u.val = 3*q)
    (after : atPlan t u n ≤ i) : x i := by
  induction drive
  · trivial
  rename_i a vs x y plan role active _ ih
  exact ⟨active.tail grid role plan after,ih⟩

theorem Linked.contact (link : Linked h x y t) (le : t ≤ i+1) :
    Strobe.contact h i ↔ x i ∧ y i := by
  rw [packed (link i le)]
  simp

end Pinwheel.Collective.Team
