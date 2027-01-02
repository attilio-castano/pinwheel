import Pinwheel.Collective.PassiveClause

/-! Record an exceptional plan for each additional inverted wire.
Tracking a critical point needs at most p+1 extensions per wire. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {l : List (Pattern p q)} {h g : Pattern p q}
variable {m : Nat} {b : Trial p q}

def override (g h : Pattern p q) (i : Fin p) : Pattern p q :=
  fun j => if j = i then h j else g j

def edits (g h : Pattern p q) :=
  g :: (List.finRange p).map (override g h)

def coding (c : Pattern p q) (l family : List (Pattern p q)) :=
  ∀ e w, region c l (fill e w) → ∃ g ∈ family, tracks (region c l) c g e w

variable {family : List (Pattern p q)}

theorem coding.add (prior : coding c l family) (h : Pattern p q) :
    coding c (h::l) (family.flatMap (fun g => edits g h)) := by
  intro e w inside
  obtain ⟨off,tail⟩ := missing.cons.mp inside.2
  obtain ⟨g,mem,track⟩ := prior e w ⟨inside.1,tail⟩
  have keep (i) (no : ¬land h (fill e (flip w i))) (bad : ¬region c (h::l) (fill e (flip w i))) :
      Relevant (c i) (g i) (e i) := track i fun ok =>
    bad ⟨ok.1,missing.cons.mpr ⟨no,ok.2⟩⟩
  by_cases some : ∃ i, land h (fill e (flip w i))
  · obtain ⟨i,hit⟩ := some
    refine ⟨override g h i,List.mem_flatMap.mpr ⟨g,mem,?_⟩,?_⟩
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    intro j bad
    by_cases eq : j = i
    · subst j; rw [override,if_pos rfl]; exact turns inside.1 off hit
    rw [override,if_neg eq]
    exact keep j (fun on => eq (owner off on hit)) bad
  exact ⟨g,List.mem_flatMap.mpr ⟨g,mem,List.mem_cons_self⟩,fun i => keep i (not_exists.mp some i)⟩

theorem edits.length (family : List (Pattern p q)) (h : Pattern p q) :
    (family.flatMap (fun g => edits g h)).length = family.length * (p+1) := by
  induction family
  · simp
  rename_i g l ih
  rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  simp [edits]

theorem choices (c : Pattern p q) (l : List (Pattern p q)) :
    ∃ family, coding c l family ∧ family.length = (p+1)^(l.length-1) := by
  induction l
  · refine ⟨[c],?_,by simp⟩
    intro e w yes
    refine ⟨c,List.mem_cons_self,?_⟩
    intro i bad
    exact Or.inl (land.cut yes.1 (fun on => bad ⟨on,by simp [missing]⟩))
  rename_i h l ih
  by_cases nil : l = []
  · subst l
    exact ⟨[h],fun _ _ yes => ⟨h,List.mem_cons_self,firstClause yes⟩,by simp⟩
  obtain ⟨f,tracks,len⟩ := ih
  refine ⟨_,tracks.add h,?_⟩
  have : l.length ≠ 0 := fun h => nil (List.length_eq_zero_iff.mp h)
  rw [edits.length,len,List.length_cons,← Nat.pow_succ]
  congr 1
  omega

end Pinwheel.Collective.Passive
