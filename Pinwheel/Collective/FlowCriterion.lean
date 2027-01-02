import Pinwheel.Collective.FlowUnique

/-! A static test at minimum width. These conditions suffice even for
direct endings on every word that omits the final B. -/
namespace Pinwheel.Collective.Flow.Rigid

open Duplex
open Horizon (early snapshot Related)

variable {ι ρ : Type} {t j k n : Nat} {c d : Nat → Pair} {D : ρ → Nat → Pair}
  {x y : Pair} {u v w : List Pair} {s r : Phase}
open Horizon (Address pos side entry anyA reading)
variable {a : Address t} {p : Address t → ρ}

def Scheduled (t : Nat) (c : Nat → Pair) (D : ρ → Nat → Pair) :=
  KeepA t c ∧ KeepB t c ∧ (∀ n, t = n+2 → (c (n+1)).right = false) ∧
    ∃ p : Address t → ρ, (∀ a b, p a = p b → a = b) ∧
      (∀ i, ∃ a, p a = i) ∧ ∀ a, Prescribed (D (p a)) a

theorem Scheduled.direct (s : Scheduled t c D) (l : u.length+1 = t) (x : Pair)
    (e : x.right = false) : Direct c D (u ++ [x]) := by
  intro i
  rw [append,Nat.zero_add,run,run]
  cases u
  · rw [run]; grind [update,hold]
  rename_i y u
  rw [List.length_cons] at l
  have z := s.2.2.1 u.length l.symm
  rw [List.length_cons]
  generalize run c (D i) 0 .live (y::u) = q
  cases q <;> grind [update,hold]

theorem read_ready (x : KeepA t c) (y : KeepB t c) (r : Prescribed d a)
    (m : u.length = t) : (!bit c d u) = reading t (snapshot u) a := by
  rw [bit,scan x y (by omega),r.read (by omega) (by omega),Nat.sub_zero]
  cases a <;> rfl

theorem Scheduled.full (s : Scheduled t c D) : Full t c D := by
  constructor
  · intro u v l m q
    obtain ⟨p,_,_,r⟩ := s.2.2.2
    apply Classical.byContradiction
    intro z
    apply q
    apply Horizon.separate (l ▸ Horizon.label u) (m ▸ Horizon.label v)
    funext a
    rw [←read_ready s.1 s.2.1 (r a) l,←read_ready s.1 s.2.1 (r a) m]
    have y : bit c (D (p a)) u = bit c (D (p a)) v :=
    Classical.byContradiction (fun ne => z ⟨p a,ne⟩)
    rw [y]
  intro u e
  exact ⟨false,s.direct e A rfl⟩

theorem criterion (w : Crossing.Whole ρ (t+(t-1))) :
    Full t c D ↔ Scheduled t c D := by
  refine ⟨?_,Scheduled.full⟩
  intro h
  obtain ⟨p,i,o,r,_⟩ := h.unique w
  exact ⟨h.keepA,h.keepB,fun n e => (show Full (n+2) c D from e ▸ h).release,p,i,o,r⟩

open Horizon (Installation Registers)
variable {α : Type} {ι' : α → Type} {src : List α}
  {F : (a : α) → Installation (ι' a) ρ} {out : α → ρ → Bool}

theorem Template.rigidity (h : Template F src c D) (b : Registers F src out)
    (n : src.Nodup) (s : src.length = Horizon.size t) (d : ∀ a ∈ src, (F a).code.length = t)
    (inj : ∀ a ∈ src, ∀ z ∈ src, out a = out z → a = z)
    (w : Crossing.Whole ρ (t+(t-1))) :
    Scheduled t c D ∧ ∃ p : Address t → ρ, (∀ a b, p a = p b → a = b) ∧
      (∀ i, ∃ a, p a = i) ∧
      ∀ a ∈ src, ∀ i, out a (p i) = reading t (snapshot (F a).report.words) i := by
  have full := h.full b n s d inj
  obtain ⟨p,x,y,_,r⟩ := full.unique w
  refine ⟨(criterion w).mp full,p,x,y,?_⟩
  intro a ha i
  have l : (F a).report.words.length = (F a).code.length := Duplex.size ..
  have e := r i (F a).report.words (l.trans (d a ha))
  rwa [h.project b ha (p i) rfl l,Bool.not_not] at e

end Pinwheel.Collective.Flow.Rigid
