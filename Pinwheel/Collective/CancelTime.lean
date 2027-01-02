import Pinwheel.Collective.CancelThree

/-! First conflict times are observable in the identity of an unpaired third member. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

def conflict (u : Action ι) (x y : ι) := arrow u x y || arrow u y x

def time : List (Action ι) → ι → ι → Nat
  | [],_,_ => 0
  | u::w,x,y => if conflict u x y then 0 else time w x y+1

def first (w : List (Action ι)) (x y z : ι) :=
  time w x y < time w x z ∧ time w x y < time w y z

def Triple (xs : List ι) (x y z : ι) := x ∈ xs ∧ y ∈ xs ∧ z ∈ xs ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem comm (w : List (Action ι)) (x y : ι) : time w x y = time w y x := by
  induction w
  · rfl
  rename_i u w ih
  rw [time,time,ih,conflict,conflict,Bool.or_comm]

theorem first.flip (h : first w x y z) : first w y x z := by
  rw [first,comm w y x]
  exact ⟨h.2,h.1⟩

theorem Triple.nod (d : Triple xs x y z) : [x,y,z].Nodup := by
  simp [d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2]

theorem Triple.sub (d : Triple xs x y z) : [x,y,z] ⊆ xs := by
  simp [d.1,d.2.1,d.2.2.1]

theorem Triple.rotate (d : Triple xs x y z) : Triple xs y z x := by
  unfold Triple at *
  grind

theorem quiet_time (q : quiet u xs) (a : x ∈ xs) (b : y ∈ xs) :
    time (u::w) x y = time w x y+1 := by
  simp [time,conflict,q x a y b,q y b x a]

theorem quiet_first (q : quiet u xs) (a : x ∈ xs) (b : y ∈ xs) (c : z ∈ xs) :
    first (u::w) x y z ↔ first w x y z := by
  simp only [first,quiet_time q a b,quiet_time q a c,quiet_time q b c,Nat.add_lt_add_iff_right]

theorem time_le (w : List (Action ι)) (x y : ι) : time w x y ≤ w.length := by
  induction w
  · exact Nat.le_refl _
  rename_i u w ih
  rw [time,List.length_cons]
  split <;> omega

theorem Small.hit (h : Small w xs) (a : x ∈ xs) (b : y ∈ xs) (ne : x ≠ y) :
    time w x y < w.length := by
  have sub : [x,y] ⊆ xs := by simp [a,b]
  have ok := h.restrict sub
  clear a b h sub
  induction w
  · have := ok.short (by simp [ne])
    simp at this
  rename_i u w ih
  by_cases eq : conflict u x y = true
  · simp [time,eq]
  have q : quiet u [x,y] := by
    have e := ok.loop (x:=x) (by simp)
    have d := ok.loop (x:=y) (by simp)
    simp [conflict] at eq
    simp [quiet,e,d,eq]
  have yes := ih (ok.tail (List.Subset.refl _) q)
  simp [time,eq,yes]

theorem Edge.immediate (e : Edge u xs x y) (w : List (Action ι)) :
    time (u::w) x y = 0 := by
  have key := (e.links _ e.a _ e.b).mpr (.inl ⟨rfl,rfl⟩)
  simp [time,conflict,key]

theorem Edge.forces (e : Edge u xs x y) (d : Triple xs x y z) (w : List (Action ι)) :
    first (u::w) x y z := by
  obtain ⟨a,b,c,ne,l,r⟩ := d
  unfold first
  rw [e.immediate]
  have e₁ := quiet_time (w:=w) (e.omit (ys:=[x,z]) (by simp [a,c])
    (.inr (by simp [ne.symm,r]))) (x:=x) (y:=z) (by simp) (by simp)
  have e₂ := quiet_time (w:=w) (e.omit (ys:=[y,z]) (by simp [b,c])
    (.inl (by simp [ne,l]))) (x:=y) (y:=z) (by simp) (by simp)
  omega

end Pinwheel.Collective.Cancel
