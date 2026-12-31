import Pinwheel.Collective.PassiveAssign

/-! Use the local packing for each possible assignment of extra
disjunctions. In their absence a single code suffices. A path
entirely of inverted lines needs at least p individual witnesses. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {l : List (Pattern p q)} {h g : Pattern p q}
variable {m : Nat} {b : Trial p q}

def catches (c : Pattern p q) (family : List (Pattern p q)) (e : Face p q) :=
   ∃ g ∈ family, ∀ i, Relevant (c i) (g i) (e i)

theorem catches.few (a : Fin q) (c : Pattern p q) (family : List (Pattern p q)) :
    Few (catches c family) (family.length*(2^q)^p) := by
  induction family
  · exact ⟨[],Nat.zero_le _,by simp [catches]⟩
  rename_i h l ih
  rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
  have one := incidences (s := fun e => ∀ i, Relevant (c i) (h i) (e i))
    (c := c) (d := h) a (fun _ yes => yes)
  apply (one.add ih).imp
  rintro e ⟨g,on,good⟩
  rcases List.mem_cons.mp on with rfl|rest
  · exact Or.inl good
  exact Or.inr ⟨_,rest,good⟩

theorem region.price (a : Fin q) (c : Pattern p q) (l : List (Pattern p q)) :
    Few (Critical (region c l)) ((p+1)^(l.length-1)*(2^q)^p) := by
  obtain ⟨family,code,len⟩ := choices c l
  rw [←len]
  apply (catches.few a c family).imp
  rintro e ⟨w,on,bad⟩
  obtain ⟨g,mem,track⟩ := code e w on
  exact ⟨g,mem,fun i => track i (bad i)⟩

theorem missing.width (go : Critical (missing l) e) : p ≤ l.length := by
  by_cases pos : 0 < p
  · obtain ⟨w,on,all⟩ := go
    have one (g : Pattern p q) : ∃ j : Fin p, g ∈ l → ¬(g j).read (fill e w j) := by
      by_cases mem : g ∈ l
      · obtain ⟨j,no⟩ := not_forall.mp (on g mem)
        exact ⟨j,fun _ => no⟩
      exact ⟨⟨0,pos⟩,fun yes => False.elim (mem yes)⟩
    obtain ⟨pick,off⟩ := axiomOfChoice one
    have le : (List.finRange p).length ≤ (l.map pick).length := by
      apply (List.nodup_finRange p).length_le_of_subset
      intro i _
      obtain ⟨g,bad⟩ := not_forall.mp (all i)
      obtain ⟨mem,hit⟩ := not_imp.mp bad
      apply List.mem_map.mpr
      refine ⟨g,mem,?_⟩
      apply byContradiction
      intro ne
      exact off g mem (by simpa [fill,flip,ne] using (not_not.mp hit) (pick g))
    simpa using le
  omega

end Pinwheel.Collective.Passive
