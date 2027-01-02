import Pinwheel.Collective.CancelPeel

/-! A counter comparison and the residual graph suffice for all synthesis costs on a complete attainable policy. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable {f : Request ι} {r d : Seen ι}

variable [DecidableEq ι]

def checks (xs : List ι) (c : ι → ι → Nat) : Seen ι → List (Action ι) → Prop
  | r,[] => done xs r
  | r,u::v => peel xs c r u ∧ checks xs c (grow r u) v

theorem checks_iff (h : Small w xs) (q : frontier xs w r) :
    checks xs (score w xs) r v ↔ legal xs (first w) r v := by
  induction v generalizing r
  · rfl
  rename_i u v ih
  rw [checks,legal,←testCut h q]
  constructor
  · exact fun ⟨a,b⟩ => ⟨a,(ih (q.step a)).mp b⟩
  exact fun ⟨a,b⟩ => ⟨a,(ih (q.step a)).mpr b⟩

theorem counterLaw (h : Small w xs) (d : duels v) :
    checks xs (score w xs) noneSeen v ↔
      Small v xs ∧ ∀ ys ⊆ xs, ys.Nodup → run w ys = run v ys := by
  rw [checks_iff h (frontier.base _ _),initialLaw d]
  constructor
  · rintro ⟨g,k⟩
    have e : sufficesFor w v xs := fun x y z t a => (g.winner t).mp (k x y z t a)
    exact ⟨g,(interface h g).mp (e.same h)⟩
  rintro ⟨g,e⟩
  refine ⟨g,?_⟩
  intro x y z t a
  rw [←e _ t.sub t.nod]
  exact (h.winner t).mpr a

theorem budget (h : Small w xs) (n : Nat) :
    (∃ v, Small v xs ∧ v.length ≤ n ∧ ∀ ys ⊆ xs, ys.Nodup → run w ys = run v ys) ↔
      ∃ v, duels v ∧ v.length ≤ n ∧ checks xs (score w xs) noneSeen v := by
  constructor
  · rintro ⟨v,g,e,p⟩
    obtain ⟨d,l,a,_,c⟩ := normalForm g
    exact ⟨_,d,by omega,(counterLaw h d).mpr ⟨a,fun ys b k => (p ys b k).trans (c _ b).1.symm⟩⟩
  rintro ⟨v,d,e,k⟩
  have a := (counterLaw h d).mp k
  exact ⟨v,a.1,e,a.2⟩

end Pinwheel.Collective.Cancel
