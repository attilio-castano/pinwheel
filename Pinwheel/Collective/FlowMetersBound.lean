import Pinwheel.Collective.FlowMetersEnd

/-! With two sums at most one job can dispense with a fresh listener. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {j r : Test ι Bool} {l : List (Test ι Bool)} {k : Bool}

theorem stronger (h : Strong g p l) (old1 : l.length = 1 → old g p) :
    l.length ≤ (ready g p).length := by
  induction l generalizing p
  · simp
  rename_i j l ih
  cases l
  · exact final h (old1 rfl)
  rename_i r l
  by_cases e : sees g p j yesB
  · have b := decreases e
    have y := ih (h.tail yes_b) (fun _ => no_early)
    rw [List.length_cons]; omega
  have v : sees g p j yesA := by
    apply Classical.byContradiction
    intro n
    have t := obligated h.basic ⟨n,e⟩
    have x := forced h e
    grind [BothB,FullPair,yesA,yesB]
  have b := decreases v
  have y : (r::l).length ≤ (ready g (change p j yesA)).length := by
    cases l
    · exact last_pair h e
    exact ih (h.tail yes_a) (by simp)
  rw [List.length_cons]
  omega

theorem two (h : Solves g p l) : l.length ≤ (ready g p).length + 1 := by
  induction l generalizing p
  · simp
  rename_i j l ih
  cases l
  · simp
  rename_i r l
  by_cases a : sees g p j yesB
  · have y := ih (h.tail yes_b)
    have b := decreases a
    rw [List.length_cons]; omega
  by_cases b : sees g p j yesA
  · have y := ih (h.tail yes_a)
    have e := decreases b
    rw [List.length_cons]; omega
  have t := stronger (strengthen h ⟨b,a⟩) (fun _ => no_early)
  have z := included (g:=g) (p:=p) (j:=j) (a:=yesB)
  rw [List.length_cons]
  exact Nat.succ_le_succ (Nat.le_trans t z.length_le)

end Pinwheel.Collective.Flow.Counters
