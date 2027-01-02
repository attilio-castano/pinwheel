import Pinwheel.Collective.CatalanCost

/-! Within one date, increasing cuts cannot lower the same level twice. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {k d i j r s x y : Int} {a : Map}

variable {rs qs : List Int} {vs ws : List Bool}

def closed : List Int → List Bool → Int → Bool
  | [], _, _ => false
  | _::_, [], _ => false
  | r::rs, v::vs, i => if i = r then v else closed rs vs i

def rise (rs : List Int) := rs.Pairwise (· < ·)

theorem closed.mem (h : closed rs vs i) : i ∈ rs := by
  induction rs generalizing vs
  · simp [closed] at h
  rename_i x xs ih
  cases vs
  · simp [closed] at h
  rw [closed] at h
  split at h
  · simp_all
  exact List.mem_cons_of_mem _ (ih h)

theorem closed.merge (rs : List Int) (same : vs.length = ws.length) (i) :
    closed rs (List.zipWith (· || ·) vs ws) i = (closed rs vs i || closed rs ws i) := by
  induction rs generalizing vs ws
  · simp [closed]
  rename_i x xs ih
  cases vs <;> cases ws <;> simp [closed] at same ⊢
  split <;> simp_all

theorem closed.read (rs : List Int) (v : Int → Bool) (i : Int) (support : v i → i ∈ rs) :
    closed rs (rs.map v) i = v i := by
  induction rs
  · simpa [closed] using support
  rename_i x xs ih
  simp only [List.map_cons,closed]
  split
  · simp_all
  rename_i ne
  exact ih (by simpa [ne] using support)

theorem wave.one (ok : rise rs) (vs : List Bool) (i : Int) :
    wave rs vs i = if closed rs vs i then i-1 else i := by
  induction rs generalizing vs i
  · simp [wave,closed]
  rename_i x xs ih
  obtain ⟨before,ordered⟩ := List.pairwise_cons.mp ok
  cases vs
  · simp [wave,closed]
  rename_i v vs
  simp only [wave,closed,ih ordered]
  by_cases eq : i = x
  · subst i
    have fixed (y) (h : y ≤ x) : closed xs vs y = false := by
      apply Bool.eq_false_iff.mpr
      intro deny
      have := before y (closed.mem deny); omega
    cases v <;> simp [gate,fixed _ (Int.le_refl x),fixed _ (by omega : x-1 ≤ x)]
  simp [gate,eq]

theorem wave.append (same : vs.length = rs.length) (qs ws i) :
    wave (rs++qs) (vs++ws) i = wave qs ws (wave rs vs i) := by
  induction rs generalizing vs i
  · simp at same; simp [same,wave]
  rename_i r rs ih
  cases vs
  · simp at same
  rename_i v vs
  simp [wave,ih (by simpa using same : vs.length = rs.length)]

theorem wave.splitAt (same : vs.length = (rs++qs).length) (i) :
    wave (rs++qs) vs i =
      wave qs (vs.drop rs.length) (wave rs (vs.take rs.length) i) := by
  have before : (vs.take rs.length).length = rs.length := by
    rw [List.length_append] at same
    rw [List.length_take]; omega
  rw [← wave.append before,List.take_append_drop]

theorem wave.inside (ok : Valid k rs) (vs) (lo : 0 ≤ i) (hi : i < k) :
    0 ≤ wave rs vs i ∧ wave rs vs i < k := by
  induction rs generalizing vs i
  · exact ⟨lo,hi⟩
  rename_i r rs ih
  cases vs
  · exact ⟨lo,hi⟩
  rename_i v vs
  have := gate.range v ok.head.1 lo hi
  exact ih ok.tail vs this.1 this.2

end Pinwheel.Collective.Catalan
