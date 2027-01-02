import Pinwheel.Collective.SevenPrivate
import Pinwheel.Collective.SevenOwners

/-! A normal record on every voter would require every one of
them to change lanes with the proposal. In particular no private
loop, single shared input, or fixed RX selector is enough. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

/-- u i b is the wire actually recorded. The other pad sees v i b.
Only the order is allowed to change with a proposal. -/
structure Layout (p : Net W) (n : Nat) (u v : Voter → Bool → W) : Prop where
  fixed : ∀ i, (u i false = u i true ∧ v i false = v i true) ∨
    (u i false = v i true ∧ v i false = u i true)
  record : ∀ i b, p.Record n i b (u i b) (v i b)

variable {p : Net W} {i j k : Voter} {b : Bool} {w : W}
  {n : Nat} {u v : Voter → Bool → W}

theorem Necessary.force (req : p.Necessary n i b w)
    (wr : p.writes j w) : p.Victim n i b j := by
  exact ⟨fun e => req.outside (e.symm ▸ wr), w, wr, req.blind⟩

theorem Layout.price (plan : p.Layout n u v) (ok : p.Works n) : Prices (p.Victim n) := by
  constructor
  · exact fun _ _ h => h.1 rfl
  · intro i b
    have req := (plan.record i b).cost ok
    obtain ⟨a,c,left,right,ne⟩ := req.two
    exact ⟨a,c,req.force left,req.force right,ne⟩
  intro i k j b l r
  cases b
  · exact l.exclusive r ok
  exact (r.exclusive l ok).symm

theorem Layout.part (plan : p.Layout n u v) (ok : p.Works n) (i k : Voter) :
    p.exposed i (u i false) (v i false) ≠ p.exposed k (u k true) (v k true) := by
  intro same
  have a := (plan.record i false).cost ok
  have c := (plan.record k true).cost ok
  rw [← same] at c
  obtain ⟨j,m,wr,also,ne⟩ := a.two
  have eq := (a.force wr).exclusive (c.force wr) ok
  subst k
  exact ne ((plan.price ok).atMostOne ⟨a.force wr,c.force wr⟩ ⟨a.force also,c.force also⟩)

theorem Layout.switch (plan : p.Layout n u v) (ok : p.Works n) (i : Voter) :
    u i false = v i true ∧ v i false = u i true := by
  rcases plan.fixed i with fixed|swap
  · have diff := plan.part ok i i
    exact (diff (by rw [fixed.1,fixed.2])).elim
  exact swap

theorem Layout.public (plan : p.Layout n u v) (ok : p.Works n) (i : Voter) (b : Bool) :
    ¬p.Private i (u i b) := by
  intro own
  have rem := ((plan.record i b).locality own).outside own ok
  obtain ⟨a,c⟩ := plan.switch ok i
  have diff := plan.part ok i i
  cases b
  · simp [exposed,own,← c,rem] at diff
  simp [exposed,own,a,rem] at diff

theorem Layout.cost (plan : p.Layout n u v) (ok : p.Works n)
    (i : Voter) (b : Bool) : p.Necessary n i b (u i b) := by
  simpa [exposed,plan.public ok i b] using (plan.record i b).cost ok

theorem Layout.separate (plan : p.Layout n u v) (ok : p.Works n)
    (i k : Voter) : u i false ≠ u k true := by
  simpa [exposed,plan.public ok] using plan.part ok i k

theorem Layout.onlyTwo (plan : p.Layout n u v) (a c : W)
    (two : ∀ i b, u i b = a ∨ u i b = c) : ¬p.Works n := by
  intro ok
  obtain ⟨j,_,t,_⟩ := (plan.cost ok 0 false).two
  have notSame : u j false ≠ u 0 false :=
    fun eq => (plan.cost ok j false).outside (eq.symm ▸ t)
  have l := plan.separate ok 0 0
  have r := plan.separate ok j 0
  grind

end Net

end Pinwheel.Collective.Seven.Record
