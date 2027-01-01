import Pinwheel.Collective.FlowFirstRoles

/-! The entire direct decoding function is forced up to a permutation
of the minimum number of receivers. The physical schedules need not be unique. -/
namespace Pinwheel.Collective.Flow.Rigid

open Duplex
open Horizon (early snapshot Related)

variable {ι ρ : Type} {t j k n : Nat} {c d : Nat → Pair} {D : ρ → Nat → Pair}
  {x y : Pair} {u v w : List Pair} {s r : Phase}
open Horizon (Address pos side entry anyA reading)
variable {a : Address t} {p : Address t → ρ}

theorem blind (h : ∀ j, k ≤ j → j < k+u.length → (d j).left = false) :
    wins d k u = false := by
  induction u generalizing k
  · rfl
  rename_i x u ih
  rw [List.length_cons] at h
  rw [wins,h k (by omega) (by omega),ih (fun j a b => h _ (by omega) (by omega))]
  simp

theorem listen_all (a : ∀ j, k ≤ j → j < k+u.length → (d j).left = true)
    (b : ∀ j, k ≤ j → j+1 < k+u.length → (d j).right = false) :
    wins d k u = anyA u := by
  induction u generalizing k
  · rfl
  rename_i x u ih
  rw [List.length_cons] at a b
  rw [wins,a k (by omega) (by omega)]
  cases e : u
  · simp [wins,anyA]
  have z : u.length ≠ 0 := by simp [e]
  rw [←e,b k (by omega) (by omega),
    ih (fun j l m => a _ (by omega) (by omega)) (fun j l m => b _ (by omega) (by omega))]
  simp [anyA]

theorem Prescribed.now (h : Prescribed d a) (l : pos a + (x::u).length = t) :
    wins d (pos a) (x::u) = Horizon.sample (side a) (entry (snapshot (x::u)) 0) := by
  rw [wins,Horizon.here,List.length_cons] at *
  unfold Prescribed at h
  split at h
  · rename_i s
    have r : d (pos a) = B := h.1.2
    rw [r,listen_all (fun j y z => h.2.1 j y (by omega))
    (fun j y z => h.2.2 j y (by omega))]
    simp [Horizon.sample,s,B]
  rename_i s
  have r : (d (pos a)).left = true := h.1.2
  rw [r,blind (fun j y z => h.2 j y (by omega))]
  simp [Horizon.sample,s]

theorem Prescribed.before (h : Prescribed d a) (l : k < pos a) : d k = empty := by
  unfold Prescribed at h
  split at h <;> exact h.1.1 k (by omega) (by omega)

theorem Prescribed.read (h : Prescribed d a) (l : k + u.length = t) (e : k ≤ pos a) :
    wins d k u = Horizon.sample (side a) (entry (snapshot u) (pos a - k)) := by
  induction u generalizing k
  · cases a <;> simp [pos] at e <;> simp at l <;> omega
  rename_i x u ih
  by_cases z : k = pos a
  · subst k
    rw [Nat.sub_self]
    exact h.now l
  rw [wins,h.before (by omega),ih (by simp at l; omega) (by omega),
    show pos a - k = pos a - (k+1)+1 by omega,Horizon.later]
  simp [empty]

theorem Full.unique (h : Full t c D) (w : Crossing.Whole ρ (t+(t-1))) :
    ∃ p : Address t → ρ, (∀ a b, p a = p b → a = b) ∧ (∀ i, ∃ a, p a = i) ∧
      (∀ a, Prescribed (D (p a)) a) ∧
      ∀ a (u : List Pair), u.length = t → (!bit c (D (p a)) u) = reading t (snapshot u) a := by
  obtain ⟨p,m⟩ := h.assign
  refine ⟨p,fun _ _ => m.inject,m.onto w,m.roles h w,?_⟩
  intro a u e
  rw [h.scan e,(m.roles h w a).read (by omega) (by omega),Nat.sub_zero]
  cases a <;> rfl

end Pinwheel.Collective.Flow.Rigid
