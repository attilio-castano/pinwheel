import Pinwheel.Collective.StarsChoose

/-! The exact invitation price. Any test masks, any numbers of waits
with opt enabled. All publications still cost a stop and a retirement. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat} {s t : Nat} {opt : Bool} {rs : List (Row n)} {x : Name}

def Rule (opt : Bool) (rs : List (Row n)) :=
  opt = false → ∀ i, ∀ r ∈ rs, (r.test i).isSome = true

def Realizes (opt : Bool) (s : Nat) (rs : List (Row n)) :=
  cost (widths rs) ≤ s ∧ Isolates rs ∧ Rule opt rs

theorem checked (i : Fin n) :
    fee rs i = ((widths rs).length : Int) ↔ ∀ r ∈ rs, (r.test i).isSome = true := by
  simp [fee,widths,Int.natCast_inj,List.length_filter_eq_length_iff]

theorem Rule.strip (h : Rule opt rs) : Rule opt (Stars.strip rs) := by
  intro b i r m
  exact h b i r (List.mem_filter.mp m).1

theorem population_full (h : Isolates rs) (t : Rule false rs) :
    n ≤ number (widths rs) (widths rs).length := by
  obtain ⟨f,p,q,v⟩ := h.signatures
  rw [←size]
  have g : names f ⊆ layer (widths rs) (widths rs).length := by
    intro x m
    refine mem_layer.mpr ⟨p x m,?_⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rw [v,checked]
    exact t rfl i
  simpa [names] using q.distinct.length_le_of_subset g

theorem population_bound (h : Isolates rs) (t : Rule opt rs) (p : Proper (widths rs)) :
    n ≤ places opt (widths rs) := by
  cases opt
  · exact population_full h t
  exact h.limit p

theorem ceiling (m : Realizes opt s rs) : n ≤ limit opt s := by
  obtain ⟨z,h,t⟩ := m
  exact Nat.le_trans (population_bound h.stripped t.strip proper_strip)
    (optimal ⟨proper_strip,Nat.le_trans strip_cost z⟩)

theorem build (e : n ≤ limit opt s) :
    Realizes opt s (code (offer opt s) (give (w:=offer opt s) (k:=tier opt (offer opt s)) e)) := by
  have z := label (w:=offer opt s) (k:=tier opt (offer opt s)) e
  refine ⟨by rw [widths_code]; exact ready.2,z.isolate,?_⟩
  intro b i
  rw [←checked,z.1.price,z.2.1,widths_code,tier]
  simp [b]

theorem invitation : (∃ rs : List (Row n), Realizes opt s rs) ↔ n ≤ limit opt s := by
  exact ⟨fun ⟨_,e⟩ => ceiling e,fun e => ⟨_,build e⟩⟩

end Pinwheel.Collective.Stars
