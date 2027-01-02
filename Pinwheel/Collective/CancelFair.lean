import Pinwheel.Collective.CancelTriple

/-! Sufficient conditions for synthesis. Use reciprocal instructions and realize a strict first edge in every triangle. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

structure Fair (w : List (Action ι)) : Prop where
  loop : ∀ u ∈ w, ∀ x, arrow u x x = false
  reciprocal : ∀ u ∈ w, ∀ x y, arrow u x y = arrow u y x

def fullSet (w : List (Action ι)) (xs : List ι) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → time w x y < w.length

def triangles (w : List (Action ι)) (xs : List ι) :=
  ∀ x y z, Triple xs x y z → first w x y z ∨ first w y z x ∨ first w z x y

def duels (w : List (Action ι)) := ∀ u ∈ w, ∃ k, u = Handshake.duel k

theorem duels.fair (d : duels w) : Fair w := by
  constructor
  · intro u h x
    obtain ⟨k,rfl⟩ := d u h
    unfold arrow
    simp only [Handshake.duel]
    cases k x <;> rfl
  intro u h x y
  obtain ⟨k,rfl⟩ := d u h
  simp only [arrow,Handshake.duel]
  cases k x <;> cases k y <;> rfl

theorem duels.held (d : duels w) : Cancel.held w := by
  intro u h
  obtain ⟨k,rfl⟩ := d u h
  rfl

theorem Fair.tail (d : Fair (u::w)) : Fair w := by
  exact ⟨fun v m => d.loop v (.tail _ m),fun v m => d.reciprocal v (.tail _ m)⟩

theorem Fair.one (d : Fair w) (x : ι) : run w [x] = [x] := by
  apply unchanged
  intro u m
  simp [quiet,d.loop u m]

theorem Fair.two (d : Fair w) (hit : time w x y < w.length) :
    run w [x,y] = [] := by
  induction w
  · simp [time] at hit
  rename_i u w ih
  have both := d.reciprocal u (.head _) x y
  cases a : arrow u x y
  · have q : quiet u [x,y] := by simp [quiet,d.loop u (.head _),←both,a]
    rw [run,fixed q]
    apply ih d.tail
    simpa [time,conflict,a,←both] using hit
  simp [run,stage,keep,←both,a,none]

theorem Fair.three (d : Fair w) (best : first w x y z)
    (members : ∀ i, i ∈ ys ↔ i = x ∨ i = y ∨ i = z) : run w ys ≠ [] := by
  induction w
  · simp [time,first] at best
  rename_i u w ih
  have xx := d.loop u (.head _)
  have sym := d.reciprocal u (.head _)
  have nz : arrow u x z = false := by
    cases h : arrow u x z
    · rfl
    simp [first,time,conflict,h] at best
  have ny : arrow u y z = false := by
    cases h : arrow u y z
    · rfl
    simp [first,time,conflict,h] at best
  have a : x ∈ ys := (members x).mpr (.inl rfl)
  have b : y ∈ ys := (members y).mpr (.inr (.inl rfl))
  have c : z ∈ ys := (members z).mpr (.inr (.inr rfl))
  rw [run]
  cases h : arrow u x y
  · have q : quiet u ys := by
      intro i ai j aj
      have e := sym y x
      have f := sym z x
      have g := sym z y
      grind
    rw [fixed q]
    exact ih d.tail ((quiet_first q a b c).mp best)
  have zyes : z ∈ stage u ys := by
    rw [member]
    exact ⟨c,fun i mi => by grind⟩
  have zonly (i : ι) (m : i ∈ stage u ys) : i = z := by
    obtain ⟨mi,e⟩ := member.mp m
    have ax := e x a
    have by' := e y b
    have yx := sym x y
    grind
  rw [unchanged (w:=w) (xs:=stage u ys) (by
    intro v hv i ai j aj
    rw [zonly i ai,zonly j aj,d.tail.loop v hv])]
  exact List.ne_nil_of_mem zyes

theorem Fair.small (d : Fair w) (all : fullSet w xs) (tri : triangles w xs) :
    Small w xs := by
  intro ys sub nod len
  match ys with
  | [] => simp [correct,none]
  | [x] => simp [correct,d.one]
  | [x,y] => ?_
  | [x,y,z] => ?_
  | _::_::_::_::_ => simp at len
  · simp at sub nod
    simp [correct,d.two (all _ sub.1 _ sub.2 nod)]
  simp at sub nod
  have t : Triple xs x y z := ⟨sub.1,sub.2.1,sub.2.2,nod.1.1,nod.1.2,nod.2⟩
  simp [correct]
  rcases tri x y z t with e|e|e <;> exact d.three e (by intro i; simp <;> grind)

end Pinwheel.Collective.Cancel
