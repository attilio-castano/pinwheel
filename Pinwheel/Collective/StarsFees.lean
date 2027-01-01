import Pinwheel.Collective.StarsTests

/-! Each vehicle chooses one accepting witness to its own call. The choice
is immaterial. The witnesses are incomparable and record the exact number
of requirements, even if each test accepts more than one letter. -/
namespace Pinwheel.Collective.Stars

variable {n u a d : Nat} {w : List Nat} {x y : Name} {l : Family}
  {v i j : Fin n} {value : Int → Nat}
  {r : Row n} {rs : List (Row n)} {f : Fin n → Name}

def Separated (f : Fin n → Name) := ∀ i j, below (f i) (f j) → i = j

def strip (rs : List (Row n)) := rs.filter (fun r => 0 < r.width)

theorem Separated.injective (h : Separated f) (e : f i = f j) : i = j := by
  apply h
  rw [e]
  exact refl _

theorem Separated.distinct (h : Separated f) : (names f).Nodup := by
  rw [names,List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact List.Pairwise.imp (fun {_ _} ne e => ne (h.injective e)) (List.nodup_finRange _)

theorem Separated.proper (h : Separated f) : Antichain (names f) := by
  intro x hx y hy e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  rw [h i j e]

theorem Isolates.signatures (h : Isolates rs) :
    ∃ f : Fin n → Name, Inside (widths rs) (names f) ∧ Separated f ∧
      ∀ i, rank (f i) = fee rs i := by
  have p (i : Fin n) := ((h i i).mpr rfl).record
  let g (i : Fin n) := (p i).choose
  have z (i : Fin n) : Cert rs i (g i) := (p i).choose_spec
  refine ⟨g,?_,?_,fun i => (z i).price⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (z i).ok
  intro i j e
  exact (h i j).mp ((z i).deliver (z j) e)

theorem Isolates.price (h : Isolates rs) (p : Proper (widths rs)) :
    ((List.finRange n).map fun i => value (fee rs i)).sum ≤
    total value (layer (widths rs) (best (widths rs) value (widths rs).length)) := by
  obtain ⟨f,m,e,r⟩ := h.signatures
  have y := chosen_optimum (value:=value) p m e.distinct e.proper
  simpa [total,names,Function.comp_def,r] using y

theorem Isolates.limit (h : Isolates rs) (p : Proper (widths rs)) : n ≤ capacity (widths rs) := by
  obtain ⟨f,m,e,_⟩ := h.signatures
  simpa [names] using sperner p m e.distinct e.proper

theorem Isolates.zero (h : Isolates rs) (e : r ∈ rs) (u : r.width = 0) : r.test i = none := by
  have y := (h i i).mpr rfl r e
  have p : r.send i = [] := List.eq_nil_of_length_eq_zero ((r.fit i).trans u)
  cases m : r.test i
  · rfl
  simp [m,p,passes,detects] at y

theorem proper_strip : Proper (widths (strip rs)) := by
  intro d hd
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp hd
  exact of_decide_eq_true (List.mem_filter.mp m).2

theorem Isolates.stripped (h : Isolates rs) : Isolates (strip rs) := by
  intro i j
  rw [←h i j]
  constructor
  · intro m r e
    by_cases z : r.width = 0
    · rw [h.zero e z]; rfl
    exact m _ (List.mem_filter.mpr ⟨e,decide_eq_true (Nat.pos_of_ne_zero z)⟩)
  intro m r e
  exact m r (List.mem_filter.mp e).1

theorem Isolates.fee_strip (h : Isolates rs) : fee (strip rs) v = fee rs v := by
  rw [fee,fee,strip,List.filter_filter]
  congr 2
  apply List.filter_congr
  intro r e
  by_cases z : r.width = 0
  · simp [h.zero e z]
  simp [Nat.pos_of_ne_zero z]

theorem strip_cost : cost (widths (strip rs)) ≤ cost (widths rs) := by
  induction rs
  · exact Nat.le_refl _
  rename_i r rs ih
  simp [cost,widths,strip,List.filter_cons] at ih ⊢
  split <;> simp_all <;> omega

end Pinwheel.Collective.Stars
