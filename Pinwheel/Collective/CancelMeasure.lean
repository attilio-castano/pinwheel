import Pinwheel.Collective.CancelUnpack

/-! The count of unvisited unordered pairs is a termination measure for every choice of fresh comparison. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable {f : Request ι} {r d : Seen ι}

def mirror (r : Seen ι) := ∀ i j, r i j ↔ r j i

noncomputable def unseen (r : Seen ι) (p : ι × ι) : Bool := by
  classical
  exact decide (¬r p.1 p.2)

noncomputable def remaining (xs : List ι) (r : Seen ι) :=
  (allPairs xs).countP (unseen r)

theorem mirror.step (a : mirror r) (u : Action ι) : mirror (grow r u) := by
  exact fun x y => or_congr (a x y) (touched_comm u x y)

theorem decreases (a : mirror r) (p : progress xs r u) :
    remaining xs (grow r u) < remaining xs r := by
  apply Nat.lt_of_not_le
  intro bad
  have mono : ∀ e ∈ allPairs xs, unseen (grow r u) e = true → unseen r e = true := by
    intro e _
    simp [unseen,grow]
    grind
  have e := recover (p:=unseen r) (q:=unseen (grow r u)) bad mono
  obtain ⟨x,b,y,c,d,no,t⟩ := p
  rcases cover xs x b y c d with m|m
  · have h := e (x,y) m (by simp [unseen,no])
    simp [unseen,grow,t] at h
  have h := e (y,x) m (by simp [unseen,←a x y,no])
  simp [unseen,grow,(touched_comm u x y).mp t] at h

theorem mirror.degree (a : mirror r) (xs : List ι) (i j : ι) :
    Cancel.degree xs r i j = Cancel.degree xs r j i := by
  apply List.countP_congr
  intro z _
  simp only [common_iff,virgin,a i j,a j z,a z i]
  grind

theorem remaining_init (xs : List ι) : remaining xs noneSeen = Admit.edges xs.length := by
  rw [remaining,←pair_size,List.countP_eq_length]
  simp [unseen,noneSeen]

end Pinwheel.Collective.Cancel
