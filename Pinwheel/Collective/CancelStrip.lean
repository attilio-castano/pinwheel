import Pinwheel.Collective.CancelAttendance

/-! Each participant can locally replace its own offers and drop masks by a single reciprocal label. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

def label (u : Action ι) (i : ι) : Offer :=
  match u.offer i with
  | .silent => .silent
  | .left => if (u.drop i).right then .left else .silent
  | .right => if (u.drop i).left then .right else .silent

def strip (u : Action ι) := duel (label u)

def normalize (w : List (Action ι)) := w.map strip

theorem selected (u : Action ι) (i j : ι) :
    arrow (strip u) i j = true ↔
      arrow u i j = true ∧ arrow u j i = true ∧ u.offer i ≠ u.offer j := by
  rw [strip,links]
  unfold arrow label
  cases u.offer i <;> cases u.offer j <;> simp [veto] <;> grind

theorem Small.equalArrow (h : Small (u::w) xs) (a : i ∈ xs) (b : j ∈ xs) :
    arrow (strip u) i j = arrow u i j := by
  rw [Bool.eq_iff_iff,selected]
  exact ⟨And.left,fun f => ⟨f,h.opposite a b f,h.color b f⟩⟩

theorem Small.equalStage (h : Small (u::w) xs) : stage (strip u) xs = stage u xs := by
  apply List.filter_congr
  intro j b
  unfold keep
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  exact ⟨fun ⟨i,a,e⟩ => ⟨i,a,(h.equalArrow a b).symm.trans e⟩,
    fun ⟨i,a,e⟩ => ⟨i,a,(h.equalArrow a b).trans e⟩⟩

theorem Small.equalRun (h : Small w xs) : run (normalize w) xs = run w xs := by
  induction w generalizing xs
  · rfl
  rename_i u w ih
  change run (strip u::normalize w) xs = _
  rw [run,run,h.equalStage,ih (h.tail (shrinks u xs) (safe u xs))]

theorem Small.normal (h : Small w xs) : Small (normalize w) xs := by
  intro ys sub nod short
  rw [correct,(h.restrict sub).equalRun]
  exact h ys sub nod short

theorem Small.balance [DecidableEq ι] (h : Small w xs) (i : ι) :
    linger (normalize w) xs i = linger w xs i := by
  induction w generalizing xs
  · rfl
  rename_i u w ih
  change linger (strip u::normalize w) xs i = _
  rw [linger,linger,h.equalStage,ih (h.tail (shrinks u xs) (safe u xs))]

theorem Small.arrival (h : Small w xs) (a : i ∈ xs) (b : j ∈ xs) :
    time (normalize w) i j = time w i j := by
  induction w generalizing xs
  · rfl
  rename_i u w ih
  change time (strip u::normalize w) i j = _
  rw [time,time,conflict,h.equalArrow a b,h.equalArrow b a,←conflict]
  split
  · rfl
  rename_i f
  have r := h.restrict (show [i,j] ⊆ xs by simp [a,b])
  have q : quiet u [i,j] := by simp [conflict] at f; simp [quiet,h.loop a,h.loop b,f]
  rw [ih (r.tail (List.Subset.refl _) q) (by simp) (by simp)]

theorem normalForm [DecidableEq ι] (h : Small w xs) :
    duels (normalize w) ∧ (normalize w).length = w.length ∧ Small (normalize w) xs ∧
    (∀ i ∈ xs, ∀ j ∈ xs, time (normalize w) i j = time w i j) ∧
    ∀ ys ⊆ xs, run (normalize w) ys = run w ys ∧ date (normalize w) ys = date w ys := by
  refine ⟨?_,by simp [normalize],h.normal,fun _ a _ b => h.arrival a b,?_⟩
  · intro u m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact ⟨label v,rfl⟩
  intro ys sub
  have k := h.restrict sub
  refine ⟨k.equalRun,?_⟩
  funext i
  rw [date,date,k.balance]

end Pinwheel.Collective.Cancel
