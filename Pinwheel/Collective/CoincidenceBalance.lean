import Pinwheel.Collective.CoincidenceBoard

/-! A live supplier can preserve the difference of its balances by speaking during every poll. -/
namespace Pinwheel.Collective.Coincidence

open Standings (Field Member)
open Duplex (Pair Offer Action play initial full empty next vote off offers States)
open Checkpoint (awake)
variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {a p c o : Field ι} {w : List (Action ι)}
variable {q : Poll ι} {qs : List (Poll ι)}

def rank (g : List ι) (w : List (Action ι)) (i : ι) :=
  Standings.localRank w.length (Standings.rLeft g w i) (Standings.dLeft g w i)

theorem unused (p : w ≠ []) (a : awake (play g s w).finish i = true) :
    (play g s w).detectorHits i < w.length := by
  induction w generalizing s
  · contradiction
  rename_i u w ih
  by_cases e : w = []
  · subst w
    have b : off (next g u s i) = false := by simpa [play,awake] using a
    simp [play,Duplex.payD,b]
  have h := ih (s:=next g u s) e a
  have q := Bool.toNat_le (off (next g u s i))
  simp only [play,Duplex.payD,List.length_cons]
  omega

theorem balanced (p : w ≠ []) (h : uses qs i = qs.length) :
    let v := extend w qs
    (Standings.dLeft g v i = 0 ↔ Standings.dLeft g w i = 0) ∧
    Standings.rLeft g v i + Standings.dLeft g v i =
      Standings.rLeft g w i + Standings.dLeft g w i + qs.length := by
  obtain ⟨_,_,r,d⟩ := result (g:=g) (w:=w) (qs:=qs)
  have e : (extend w qs).length = w.length + qs.length := by simp [extend]
  obtain ⟨b,t⟩ := Duplex.price g initial w i
  simp only [Standings.dLeft,Standings.rLeft,r,d,e,Inhibit.plus,extraR,extraD,h]
  cases u : awake (play g initial w).finish i
  · simp only [Bool.false_eq_true,if_false]
    omega
  have v := unused p u
  simp only [if_true]
  omega

theorem preserved (p : w ≠ []) (h : uses qs i = qs.length) :
    rank g (extend w qs) i = rank g w i := by
  obtain ⟨a,b⟩ := balanced (g:=g) p h
  have e : (extend w qs).length = w.length+qs.length := by simp [extend]
  simp only [rank,Standings.localRank,a,b,e]
  split <;> omega

end Pinwheel.Collective.Coincidence
