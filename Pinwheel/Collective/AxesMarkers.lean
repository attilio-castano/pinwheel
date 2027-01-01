import Pinwheel.Collective.AxesSquare

/-! The pooled zero marker leaves both public votes unchanged for all splits with a nontrivial block. -/
namespace Pinwheel.Collective.Axes

open Rectangle (Label Box Board dot sum size mass whole matrix votes hits active Correct)
variable {n d e : Nat} {x z y u v : Label} {l : List Box} {r q : Box}
open Rectangle (collapse Supported Wired)
open Coincidence (Banks hit Coded)
variable {fs : List (Label → Bool)} {b : Banks}
open Layers (cube member)
open Rectangle (Spans)
open Coincidence (Filters Enough)
variable {g : Label → Label} {t : Label → Bool}

def banks (d e : Nat) : Banks :=
  ⟨odd d (first d) ++ odd e (second d),
    even d (first d) (empty d e) ++ even e (second d) (empty d e)⟩

def late (d : Nat) (x y : Label) :=
  !dot (first d x) (first d y) || !dot (second d x) (second d y)

theorem earlyLaw : Fixed d e (banks d e).first := by
  intro x y a _
  obtain ⟨u,v⟩ := dimensions a
  rw [banks,Coincidence.joined,oddHit u,oddHit v]
  rfl

theorem lateX (h : empty d e x = true) : late d x y = true := by
  rw [empty,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at h
  rcases h with t|t <;> simp [late,t,zero,Rectangle.dotZero]

theorem lateY (h : empty d e y = true) : late d x y = true := by
  rw [empty,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at h
  rcases h with t|t <;> simp [late,t,rightZero]

theorem lateLaw (p : 3 ≤ d+e) (a : x.length = d+e) (b : y.length = d+e) :
    active (banks d e).last x y = late d x y := by
  obtain ⟨u,v⟩ := dimensions b
  rw [banks,Coincidence.joined]
  cases h : empty d e x
  · obtain ⟨f,g⟩ := present a h
    rw [evenHit f h,evenHit g h]
    cases t : empty d e y
    · simp only [late,Bool.or_false]
    simp [lateY t]
  rw [lateX h]
  rcases (show 2 ≤ d ∨ 2 ≤ e by omega) with t|t
  · rw [missing u t h,Bool.true_or]
  rw [missing v t h,Bool.or_true]

theorem works (p : 3 ≤ d+e) : Works (d+e) (banks d e) := by
  intro x y a b
  rw [hit,earlyLaw _ _ a b,lateLaw p a b,Rectangle.dotStep (d:=d)]
  unfold early late first second
  cases dot (x.take d) (y.take d) <;> cases dot (x.drop d) (y.drop d) <;> rfl

theorem failedAtTwo : ¬Works 2 (banks 1 1) := by
  intro h
  have v := h [true,false] [true,true] rfl rfl
  exact (by decide : hit (banks 1 1) [true,false] [true,true] ≠
    dot [true,false] [true,true]) v

end Pinwheel.Collective.Axes
