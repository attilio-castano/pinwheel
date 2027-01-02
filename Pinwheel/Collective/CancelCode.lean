import Pinwheel.Collective.CancelDecode

/-! A canonical encoding for the policy, insensitive to the timing of unrelated actions. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

def code (w : List (Action ι)) (xs : List ι) :=
  (allPairs xs).map fun e => score w xs e.1 e.2

theorem size (nod : xs.Nodup) (w : List (Action ι)) :
    (code w xs).length = Admit.edges xs.length ∧ ∀ m ∈ code w xs, m+2 ≤ xs.length := by
  rw [code,List.length_map,pair_size,List.forall_mem_map]
  refine ⟨rfl,?_⟩
  rintro ⟨x,y⟩ m
  obtain ⟨a,b,d⟩ := belongs nod x y m
  exact fits w a b d

theorem equivalent (nod : xs.Nodup) (h : Small w xs) (g : Small v xs) :
    code w xs = code v xs ↔ ∀ ys ⊆ xs, ys.Nodup → run w ys = run v ys := by
  rw [←compact h g,code,code,List.map_inj_left]
  constructor
  · intro e x a y b d
    rcases cover xs x a y b d with m|m
    · exact e (x,y) m
    rw [symmetry w xs x y,symmetry v xs x y]
    exact e (y,x) m
  rintro e ⟨x,y⟩ m
  obtain ⟨a,b,d⟩ := belongs nod x y m
  exact e x a y b d

end Pinwheel.Collective.Cancel
