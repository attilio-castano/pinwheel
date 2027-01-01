import Pinwheel.Collective.FlowProbes

/-! At minimum width every required first listening role
has exactly one site. Repeated probes constrain this same site's future. -/
namespace Pinwheel.Collective.Flow.Rigid

open Duplex
open Horizon (early snapshot Related)

variable {ι ρ : Type} {t j k n : Nat} {c d : Nat → Pair} {D : ρ → Nat → Pair}
  {x y : Pair} {u v w : List Pair} {s r : Phase}

open Horizon (Address ports pos side)

def Tagged (D : ρ → Nat → Pair) (p : Address t → ρ) :=
  ∀ a, Starts (D (p a)) (pos a) (side a)

def Prescribed (d : Nat → Pair) (a : Address t) :=
  if side a then Late d (pos a) t else AOnly d (pos a) t

variable {a b : Address t} {p : Address t → ρ}

theorem Starts.nonempty {x : Bool} (s : Starts d j x) : d j ≠ empty := by
  obtain ⟨_,h⟩ := s
  cases x <;> simp [empty,B] at h ⊢ <;> grind

theorem unique (l : Starts d (pos a) (side a)) (r : Starts d (pos b) (side b)) : a = b := by
  have e : pos a = pos b := by
    have m : ¬pos a < pos b := fun k => l.nonempty (r.1 _ (by omega) (by omega))
    have n : ¬pos b < pos a := fun k => r.nonempty (l.1 _ (by omega) (by omega))
    omega
  have x := l.2
  have y := r.2
  rw [e] at x
  cases a <;> cases b <;> simp [pos,side,B] at x y e ⊢ <;> grind

theorem Full.assign (h : Full t c D) : ∃ p : Address t → ρ, Tagged D p := by
  have one (a : Address t) : ∃ i, Starts (D i) (pos a) (side a) := by
    cases a
    · rename_i j
      obtain ⟨i,k⟩ := h.early_site j.isLt
      exact ⟨i,k.1⟩
    rename_i j
    obtain ⟨i,k,_⟩ := h.late_horizon (j:=j.val) (by omega)
    exact ⟨i,k⟩
  exact ⟨fun a => Classical.choose (one a),fun a => Classical.choose_spec (one a)⟩

theorem distinct : (ports t).Nodup := by
  rw [ports,List.nodup_append]
  refine ⟨Crossing.image (List.nodup_finRange _) (fun _ _ _ _ => Sum.inl.inj),
    Crossing.image (List.nodup_finRange _) (fun _ _ _ _ => Sum.inr.inj),?_⟩
  simp

theorem Tagged.inject (k : Tagged D p) (e : p a = p b) : a = b := by
  exact unique (k a) (e.symm ▸ k b)

theorem Tagged.onto (k : Tagged D p) (w : Crossing.Whole ρ (t+(t-1))) (i : ρ) :
    ∃ a, p a = i := by
  apply Classical.byContradiction
  intro missing
  have absent : i ∉ (ports t).map p := by
    intro m
    obtain ⟨a,_,e⟩ := List.mem_map.mp m
    exact missing ⟨a,e⟩
  have z := List.nodup_cons.mpr ⟨absent,Crossing.image distinct (fun _ _ _ _ => k.inject)⟩
  obtain ⟨l,_,len,all⟩ := w
  have e := z.length_le_of_subset (l₂:=l) (fun {x} _ => all x)
  simp [ports,len] at e
  omega

theorem Tagged.only (k : Tagged D p) (w : Crossing.Whole ρ (t+(t-1))) {i : ρ}
    (l : Starts (D i) (pos a) (side a)) : i = p a := by
  obtain ⟨b,rfl⟩ := k.onto w i
  exact congrArg p (unique (k b) l)

theorem Tagged.roles (h : Full t c D) (m : Tagged D p)
    (w : Crossing.Whole ρ (t+(t-1))) (a : Address t) : Prescribed (D (p a)) a := by
  cases a
  · rename_i j
    obtain ⟨i,k⟩ := h.early_site j.isLt
    have e := m.only (a:=.inl j) w (i:=i) k.1
    subst i
    exact k
  rename_i j
  obtain ⟨i,k,q⟩ := h.late_horizon (j:=j.val) (by omega)
  have e := m.only (a:=.inr j) w (i:=i) k
  subst i
  refine ⟨k,?_,q⟩
  intro u l b
  obtain ⟨i,v,r⟩ := h.late_hears l b
  rwa [m.only (a:=.inr j) w (i:=i) v] at r

end Pinwheel.Collective.Flow.Rigid
