import Pinwheel.Collective.DispatchPorts

/-! Read the award, fallback and next set of available vehicles from one comparison. -/
namespace Pinwheel.Collective.Dispatch

open Standings (Field label hasZero)
open Opportunity (Role Round after remains Legal bids winner observed message)
open Port (cover desk car)

variable {n s a j m k t u : Nat} {g : List (Port n)} {l : Field (Port n)}
  {x : Matrix n s} {b : Pool n} {F : Format n s} {v : Fin n}
  {p : Offer s} {d : Plan s} {r : Price s} {z : Port n}

def appointment (x : Matrix n s) (j : Nat) (b : Pool n) (p : Offer s) :=
  (List.finRange n).any (takes x j b p)

def filled (x : Matrix n s) (j : Nat) (b : Pool n) (p : Offer s) :=
  p.isNone || appointment x j b p

theorem Good.beats (h : Good F) :
    F.fallback (some r) ≤ F.bid v (x v j) ↔ r.val ≤ (x v j).val := by
  rw [←Nat.not_lt,h.below,Nat.not_lt]

theorem Good.ranking (h : Good F) {i : Fin n} :
    F.bid i (x i j) ≤ F.bid v (x v j) ↔ value x j i ≤ value x j v := by
  rw [←Nat.not_lt,h.priority,Nat.not_lt]
  rfl

theorem hire (m : Ready g l t (k+1)) (h : Good F) (y : free l v = true) :
    label (contest t F x p j).bits (car v) = winner g l (contest t F x p j) ↔
    takes x j (free l) p v = true := by
  rw [first_iff (m.bidder y)]
  simp only [h.label_eq,number]
  cases p
  · have b := h.prebook v (x v j)
    exact iff_of_false (fun u => Nat.not_le_of_lt b (u (desk t) m.reserve)) Bool.false_ne_true
  rename_i r
  rw [takes_iff]
  constructor
  · intro f
    exact ⟨⟨y,h.beats.mp (f _ m.reserve)⟩,fun i u => h.ranking.mp (f _ (m.bidder u))⟩
  rintro ⟨⟨_,e⟩,u⟩ i hi
  rcases either_live hi with rfl|⟨w,rfl,t'⟩
  · exact h.beats.mpr e
  exact h.ranking.mpr (u w t')

theorem free_next (m : Ready g l t (k+1)) (h : Good F) :
    free (after g l (contest t F x p j)) = keep x j (free l) p := by
  funext i
  cases e : free l i
  · have u : l (car i) = false := e
    simp [free,after,u,keep]
  have b : l (car i) = true := e
  have y : bids (contest t F x p j) (car i) = true := by simp [bids,contest,office]
  apply Bool.eq_iff_iff.mpr
  simp only [keep,free,after,b,remains,y,if_true,Bool.true_and,bne_iff_ne,
    ne_eq,hire m h e,Bool.not_eq_true,Bool.not_eq_true']

theorem desk_wins (m : Ready g l t (k+1)) (h : Good F) :
    label (contest t F x p j).bits (desk t) = winner g l (contest t F x p j) ↔
    appointment x j (free l) p = false := by
  rw [←Bool.not_eq_true]
  constructor
  · intro u w
    obtain ⟨i,_,b⟩ := List.any_eq_true.mp w
    have e := (hire (F:=F) m h (present b)).mpr b
    rw [←u,h.label_eq,h.label_eq] at e
    cases p
    · contradiction
    exact h.exact.separate e
  intro w
  obtain ⟨_,i,c,b⟩ := best_of (m.reserve (F:=F) (x:=x) (p:=p) (j:=j))
  rcases either_live c with rfl|⟨v,rfl,e⟩
  · exact b
  exact False.elim (w (List.any_eq_true.mpr ⟨v,List.mem_finRange _,(hire m h e).mp b⟩))

structure Tagged (F : Format n s) : Prop extends Good F where
  bidFlag : ∀ i u, (F.bid i u).testBit 0 = true
  reserveFlag : ∀ p, (F.fallback p).testBit 0 = p.isNone

theorem tagged (m : 0 < s) (e : n < 2^a) : Tagged (marked n s a) := by
  exact ⟨packed m e,oddTag,bookTag⟩

theorem occupied (m : Ready g l t (k+1)) (e : Tagged F) :
    (winner g l (contest t F x p j)).testBit 0 = filled x j (free l) p := by
  cases y : appointment x j (free l) p
  · rw [←(desk_wins m e.toGood).mpr y,e.label_eq,filled,y,Bool.or_false]
    exact e.reserveFlag p
  obtain ⟨i,_,u⟩ := List.any_eq_true.mp y
  rw [←(hire m e.toGood (present u)).mpr u,e.label_eq,number,e.bidFlag,filled,y,Bool.or_true]

theorem remained (m : Ready g l t (k+1)) (h : Good F) :
    after g l (contest t F x p j) (desk t) = appointment x j (free l) p := by
  have c := m.reserve (F:=F) (x:=x) (p:=p) (j:=j)
  apply Bool.eq_iff_iff.mpr
  simp only [after,c.2.2,Bool.true_and,remains,c.2.1,if_true,bne_iff_ne,ne_eq,
    desk_wins m h,Bool.not_eq_false]

end Pinwheel.Collective.Dispatch
