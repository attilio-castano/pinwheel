import Pinwheel.Collective.FlowCut

/-! Complete tests for an early-only direct register program. The semantic
test needs supports of size at most three. The static test needs no requests. -/
namespace Pinwheel.Collective.Flow.Cut

open Admit (Graph Request)
open Repair (granted)

variable {n m i j k : Nat} {e d : Graph} {x y : Request} {w u v : List Graph}
open Sweep (joint win)

def rect (v : Vote Nat) : Graph := fun j i => v.listeners j && v.speakers i

abbrev Rectangles (w : List Graph) := ∀ d ∈ w, ∃ v, d = rect v

def Solves (n : Nat) (w : List Graph) (e : Graph) :=
  ∀ x j, j < n → run n w x j = granted n e x j

def Edges (n : Nat) (w : List Graph) (e : Graph) :=
  ∀ ⦃i j⦄, i < j → j < n → joint w j i = e j i

structure Tests (n : Nat) (w : List Graph) (e : Graph) : Prop where
  early : Earlier n w
  late : ∀ ⦃i j⦄, i < j → j < n → run n w (Admit.both i j) j = !e j i
  triple : ∀ ⦃k i j⦄, k < i → i < j → j < n →
    run n w (Sweep.three k i j) j = granted n e (Sweep.three k i j) j

structure Plan (n : Nat) (w : List Graph) (e : Graph) : Prop where
  split : Split n w
  forward : Forward n w
  edges : Edges n w e
  shortcut : Sweep.Shortcut n w

theorem Edges.same (h : Edges n w e) (b : j < n) :
    granted n (joint w) x j = granted n e x j := by
  induction j using Nat.strongRecOn
  rename_i j ih
  apply Bool.eq_iff_iff.mpr
  rw [win,win]
  unfold Edges at h
  grind

theorem Plan.solves (p : Plan n w e) : Solves n w e := by
  intro x j b
  rw [p.forward.same p.split,p.shortcut.fuses _ _ b,p.edges.same b]

theorem Solves.test (h : Solves n w e) : Tests n w e := by
  refine ⟨?_,?_,fun _ _ _ _ _ b => h _ _ b⟩
  · intro i j l b
    rw [h _ _ (by omega)]
    apply win.mpr
    refine ⟨by omega,by simp [Admit.both],?_⟩
    intro s p z
    have r := (win.mp p).2.1
    simp [Admit.both] at r
    omega
  intro i j l b
  rw [h _ _ b]
  simpa [joint,Sweep.run] using (Sweep.two (w:=[e]) l b)

theorem Earlier.split (h : Earlier n w) (r : Rectangles w) : Split n w := by
  intro d m i j k b _ _ p
  have z := h.no_self b
  obtain ⟨t,rfl⟩ := r d m
  have a := List.any_eq_false.mp z _ m
  simp [rect] at p a ⊢
  grind

theorem Tests.plan (t : Tests n w e) (r : Rectangles w) : Plan n w e := by
  have a := t.early.split r
  have b := t.early.forward
  have h : Edges n w e := by
    intro i j l c
    have z := t.late l c
    rw [b.same a,Sweep.two l c] at z
    simpa using z
  refine ⟨a,b,h,Sweep.Triples.shortcut ?_⟩
  intro k i j q l c
  rw [←b.same a,t.triple q l c,h.same c]

theorem complete (r : Rectangles w) : Solves n w e ↔ Tests n w e := by
  exact ⟨Solves.test,fun h => (h.plan r).solves⟩

theorem static (r : Rectangles w) : Solves n w e ↔ Plan n w e := by
  exact ⟨fun h => h.test.plan r,Plan.solves⟩

end Pinwheel.Collective.Flow.Cut
