import Pinwheel.Collective.CancelCompress

/-! Any list of individual pairs covering the complete graph is a valid, though possibly expensive, program. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

def basic (xs : List ι) (w : List (Action ι)) :=
  ∀ u ∈ w, ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ u = single a b

theorem basic.dual (h : basic xs w) : duels w := by
  intro u m
  obtain ⟨a,_,b,_,_,rfl⟩ := h u m
  exact ⟨Handshake.ends a b,rfl⟩

theorem basic.tail (h : basic xs (u::w)) : basic xs w := by
  exact fun r mem => h r (.tail _ mem)

theorem basic.more (h : basic xs w) (m : xs ⊆ ys) : basic ys w := by
  intro u t
  obtain ⟨a,l,b,r,d,e⟩ := h u t
  exact ⟨a,m l,b,m r,d,e⟩

theorem basic.concat (h : basic xs w) (e : basic xs v) : basic xs (w++v) := by
  intro u m
  exact (List.mem_append.mp m).elim (h u) (e u)

theorem no_head (d : a ≠ b) (h : ¬names a b x y) :
    time (single a b::w) x y = time w x y+1 := by
  exact if_neg (mt (contact d).mp h)

theorem at_head (d : a ≠ b) (h : names a b x y) :
    time (single a b::w) x y = 0 := by
  exact if_pos ((contact d).mpr h)

theorem preference (d : a ≠ b) (h : names a b x y) (no : x ≠ z) (diff : y ≠ z) :
    first (single a b::w) x y z := by
  have f : ¬names a b x z ∧ ¬names a b y z := by unfold names at *; grind
  rw [first,at_head d h,no_head d f.1,no_head d f.2]
  omega

theorem basic.tri (h : basic xs w) (hit : time w x y < w.length)
    (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) :
    first w x y z ∨ first w y z x ∨ first w z x y := by
  induction w
  · simp [time] at hit
  rename_i u w ih
  obtain ⟨a,_,b,_,ne,rfl⟩ := h u (.head _)
  by_cases xy : names a b x y
  · exact .inl (preference ne xy e f)
  by_cases yz : names a b y z
  · exact .inr (.inl (preference ne yz d.symm e.symm))
  by_cases zx : names a b z x
  · exact .inr (.inr (preference ne zx f.symm d))
  rw [no_head ne xy,List.length_cons] at hit
  have key := ih h.tail (Nat.lt_of_succ_lt_succ hit)
  have bump (i j : ι) (no : ¬names a b i j) : time (single a b::w) j i = time w j i+1 := by
    rw [comm _ j i,no_head ne no,comm w j i]
  simp only [first,no_head ne xy,no_head ne yz,no_head ne zx,bump x y xy,bump y z yz,bump z x zx,
    Nat.add_lt_add_iff_right]
  exact key

theorem basic.small (h : basic xs w) (all : fullSet w xs) : Small w xs := by
  apply h.dual.fair.small all
  rintro x y z ⟨a,b,c,d,e,f⟩
  exact h.tri (all x a y b d) d e f

end Pinwheel.Collective.Cancel
