import Pinwheel.Collective.SwitchTrim

/-! Closing a cycle and protecting the answer while the other cycles run. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {g : Nat → Nat}
  {p l₁ l₂ : Script}
  {ys zs : List Nat}

def middle (g : Nat → Nat) (x : Nat) (p : Script) :=
  park x ++ p ++ finish x (g x)

structure Cut (K : Nat) (xs : List Nat) (g : Nat → Nat) (x : Nat)
    (ys : List Nat) (p : Script) : Prop where
  work : Trim K (xs.erase x) g ys p
  save : p.length+2*ys.length+1 ≤ 2*(xs.erase x).length
  old : x ∈ xs
  smaller : g x < x

theorem cut (a : Task K xs g) (r : Pivot xs g x y) :
    ∃ ys p, Cut K xs g x ys p := by
  have hy := a.clean.mem_erase_iff.mpr ⟨Nat.ne_of_lt r.up,r.right⟩
  have out : g y ∉ xs.erase x := by rw [r.top]; exact a.clean.not_mem_erase
  have t := a.restrict (List.erase_sublist (a:=x))
  obtain ⟨ys,p,rem⟩ := strip (t.restrict (List.erase_sublist (a:=y)))
  have w := rem.more t hy out
  refine ⟨_,_,w,?_,r.left,r.back⟩
  have s := rem.length
  have e := List.length_erase_of_mem hy
  have := List.length_pos_of_mem hy
  rw [List.length_append,send_size,r.top,if_pos r.up]
  omega

theorem Cut.free (a : Task K xs g) (c : Cut K xs g x ys p) : x ∉ ys := by
  exact fun hx => a.clean.not_mem_erase (c.work.sub.subset hx)

theorem Cut.sub (c : Cut K xs g x ys p) : ys.Sublist xs := by
  exact c.work.sub.trans List.erase_sublist

theorem Cut.keep (a : Task K xs g) (c : Cut K xs g x ys p) (pos : 0 < i)
    (ok : i ∉ xs ∨ i ∈ ys) : Stable K (middle g x p) i := by
  have ne : i ≠ x := by
    intro e
    subst i
    exact ok.elim (fun h => h c.old) (c.free a)
  have stay := c.work.keep i (ok.imp_left (fun no h => no (List.mem_of_mem_erase h)))
  exact ((park_other _ ne).seq stay).seq (finish_other _ _ _ (Nat.ne_of_gt pos))

theorem Cut.parked (a : Task K xs g) (c : Cut K xs g x ys p) :
    Choice K (middle g x p) x (g x) := by
  have same : Stable K p 0 := by
    refine c.work.keep _ (.inl ?_)
    intro z
    exact Nat.lt_irrefl _ (a.positive 0 (List.mem_of_mem_erase z))
  have old := park_both (a.positive x c.old) (a.index x c.old)
  have fin := finish_both (a.target x c.old).1 c.smaller (a.index x c.old)
  have u := (old.1.seq same.1).seq fin.1
  have v := (old.2.seq same.2).seq fin.2
  simpa [Choice,middle,left,right,fee,c.smaller] using And.intro u v

theorem Cut.active (a : Task K xs g) (c : Cut K xs g x ys p)
    (hi : i ∈ xs) (out : i ∉ ys) : Choice K (middle g x p) i (g i) := by
  by_cases e : i = x
  · subst i
    exact c.parked a
  have m := c.work.active i (a.clean.mem_erase_iff.mpr ⟨e,hi⟩) out
  exact ((park_other _ e).before m).after (finish_other _ _ _ (Nat.ne_of_gt (a.positive i hi)))
    (finish_other _ _ _ (Nat.ne_of_gt (a.target i hi).1))

theorem Cut.budget (c : Cut K xs g x ys p) (r : Result K ys g l₁) :
    Budget K (middle g x p ++ l₁) xs.length := by
  have m := park_budget K x
  have b := finish_budget K x (g x)
  constructor
  · exact ((m.safe.seq c.work.passive).seq b.safe).seq r.budget.safe
  · rw [sum,middle,sum,sum]
    have q := m.limit
    have u := b.limit
    have v := r.budget.limit
    have w := c.work.edits
    have := List.length_pos_of_mem c.old
    rw [List.length_erase_of_mem c.old] at w
    omega

theorem Cut.length (c : Cut K xs g x ys p) (r : Result K ys g l₁) :
    (middle g x p ++ l₁).length ≤ 2*xs.length := by
  simp only [middle,park,finish,List.length_append,List.length_cons,List.length_nil]
  have h := c.save
  rw [List.length_erase_of_mem c.old] at h
  have := List.length_pos_of_mem c.old
  have a := r.length
  omega

theorem Cut.solve (a : Task K xs g) (b : Covered xs g) (ih : Sub K xs g)
    (c : Cut K xs g x ys p) : Solve K xs g := by
  have small := c.work.sub.length_le
  rw [List.length_erase_of_mem c.old] at small
  have := List.length_pos_of_mem c.old
  obtain ⟨w,r⟩ := ih ys (by omega) (a.restrict c.sub)
  refine ⟨middle g x p ++ w,c.budget r,c.length r,?_,?_⟩
  · intro i hi
    by_cases e : i ∈ ys
    · exact (c.keep a (a.positive i hi) (.inr e)).before (r.active i e)
    · have outside := c.work.outside a b List.erase_sublist hi e
      exact (c.active a hi e).after (r.keep i (a.positive i hi) e)
        (r.keep _ (a.target i hi).1 outside)
  · intro i pos h
    exact (c.keep a pos (.inl h)).seq (r.keep i pos (fun hi => h (c.sub.subset hi)))

end Pinwheel.Collective.Switch
