import Pinwheel.Collective.FlowSweep

/-! One simultaneous cut can delete many jobs. Compare with a priority
pass over its edges, ignoring reverse edges whose endpoints never coexist. -/
namespace Pinwheel.Collective.Flow.Cut

open Admit (Graph Request)
open Repair (granted)

variable {n m i j k : Nat} {e d : Graph} {x y : Request} {w u v : List Graph}
open Sweep (joint win)

def fire (n : Nat) (e : Graph) (x : Request) : Request := fun j =>
  decide (j < n) && x j && !(List.range n).any (fun i => x i && e j i)

def run (n : Nat) (w : List Graph) (x : Request) := w.foldl (fun r e => fire n e r) x

def Apart (n : Nat) (d : Graph) :=
  ∀ ⦃i j k⦄, i < n → j < n → k < n → d j i = true → d i k = false

def Split (n : Nat) (w : List Graph) := ∀ d ∈ w, Apart n d

def Forward (n : Nat) (w : List Graph) :=
  ∀ ⦃u d v⦄, w = u ++ d::v → ∀ ⦃i j⦄, i < j → j < n → d i j = true → joint u j i = true

def Earlier (n : Nat) (w : List Graph) :=
  ∀ ⦃i j⦄, i ≤ j → j < n → run n w (Admit.both i j) i = true

theorem alive :
    fire n d x j = true ↔ j < n ∧ x j = true ∧ ∀ i, i < n → x i = true → d j i = false := by
  simp [fire,and_assoc]

theorem cons : run n (e::w) x = run n w (fire n e x) := by
  rfl

theorem seq : run n (u++v) x = run n v (run n u x) := by
  exact List.foldl_append

theorem remains (h : run n w x j = true) : x j = true := by
  induction w generalizing x
  · exact h
  rename_i e w ih
  exact (alive.mp (ih h)).2.1

theorem excludes (b : i < n) (p : run n w x j = true) (r : run n w x i = true) :
    joint w j i = false := by
  induction w generalizing x
  · rfl
  rename_i e w ih
  rw [cons] at p r
  rw [Sweep.first,(alive.mp (remains p)).2.2 i b (alive.mp (remains r)).2.1,ih p r]
  rfl

theorem safe (b : j < n) (h : x j = true) (z : ∀ i, i < n → x i = true → joint w j i = false) :
    run n w x j = true := by
  induction w generalizing x
  · exact h
  rename_i e w ih
  simp only [Sweep.first,Bool.or_eq_false_iff] at z
  apply ih (alive.mpr ⟨b,h,fun i l p => (z i l p).1⟩)
  intro i l p
  exact (z i l (alive.mp p).2.1).2

theorem Earlier.no_self (h : Earlier n w) (b : i < n) : joint w i i = false := by
  have p := h (Nat.le_refl i) b
  exact excludes b p p

theorem Earlier.forward (h : Earlier n w) : Forward n w := by
  intro u d v z i j l b r
  subst w
  have p := h (Nat.le_of_lt l) b
  rw [seq,cons] at p
  have t := (alive.mp (remains p)).2.2 j b
  have q := h.no_self b
  cases c : joint u j i
  · have a : run n u (Admit.both i j) j = true := by
      apply safe b (by simp [Admit.both])
      intro k _ g
      simp only [Sweep.append,Bool.or_eq_false_iff] at q
      simp [Admit.both] at g
      grind
    simp [t a] at r
  rfl

theorem Apart.live (a : Apart n d) (b : i < n) (m : j < n) (h : d j i = true) :
    granted n d x i = x i := by
  apply Bool.eq_iff_iff.mpr
  rw [win]
  exact ⟨fun z => z.2.1,fun r => ⟨b,r,fun _ _ u => a b m (by omega) h⟩⟩

theorem replace (a : Apart n d)
    (f : ∀ ⦃i j⦄, i < j → j < n → d i j = true → joint u j i = true) :
    fire n d (run n u x) = granted n d (run n u x) := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [alive,win]
  constructor
  · exact fun ⟨b,p,t⟩ => ⟨b,p,fun i r l => t i (by omega) (win.mp r).2.1⟩
  rintro ⟨b,p,t⟩
  refine ⟨b,p,?_⟩
  intro i m r
  cases e : d j i
  · rfl
  rcases Nat.lt_trichotomy i j with l|eq|l
  · have q := a.live (x:=run n u x) m b e
    simp [t i (q.trans r) l] at e
  · subst j; simp [a m m m e] at e
  have g := f l m e
  simp [excludes b r p] at g

theorem Forward.prefix (f : Forward n (w++u)) : Forward n w := by
  intro a e b z
  exact f (u:=a) (v:=b++u) (by rw [z]; simp)

theorem Forward.same (f : Forward n w) (h : Split n w) :
    run n w x = Sweep.run n w x := by
  revert f h
  rw [←List.reverse_reverse w]
  generalize w.reverse = l
  induction l
  · intros; rfl
  rename_i d u ih
  rw [List.reverse_cons]
  intro f h
  have r : Split n u.reverse := fun e m => h e (List.mem_append_left _ m)
  have t : Apart n d := h d (by simp)
  rw [seq,Sweep.seq,←ih f.prefix r]
  exact replace t (f (u:=u.reverse) (d:=d) (v:=[]) rfl)

theorem Forward.earlier (f : Forward n w) (h : Split n w) : Earlier n w := by
  intro i j l b
  rw [f.same h]
  apply Sweep.safe (by omega) (by simp [Admit.both])
  intro s t p
  simp [Admit.both] at p
  omega

end Pinwheel.Collective.Flow.Cut
