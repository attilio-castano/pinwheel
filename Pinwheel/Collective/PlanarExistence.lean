import Pinwheel.Collective.PlanarDiagonal

/-! Rank-by-rank construction and a necessary and sufficient routing test. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}

def First (D : Grid) (G : Paths) (i j : Int) (p : Track) :=
  Candidate D G i j p ∧ ∀ q, Candidate D G i j q → ∀ t, t ≤ D.n → p t ≤ q t

variable {n : Int} {F : Paths}

theorem Prefix.extend (g : Prefix D G n) (runs : Runs D) (i j) :
    ∃ p, (i+j < n → p = G i j) ∧ (Cell D i j → i+j ≤ n → First D G i j p) := by
  by_cases prev : i+j < n
  · exact ⟨G i j,fun _ => rfl,fun c _ => ⟨g.ready c prev,fun _ => g.least c prev⟩⟩
  by_cases ok : Cell D i j ∧ i+j ≤ n
  · obtain ⟨c,rank⟩ := ok
    obtain ⟨R,diag⟩ := runs (j-i) (by have := c.le; omega)
    obtain ⟨p,best⟩ := (g.route diag c rfl rank).through (Nat.le_refl _)
    exact ⟨p,fun lt => (prev lt).elim,fun _ _ => best⟩
  exact ⟨G i j,fun _ => rfl,fun c rank => (ok ⟨c,rank⟩).elim⟩

theorem Candidate.replace (agree : ∀ i j, i+j < n → F i j = G i j)
    (rank : i+j ≤ n) (v : Candidate D G i j p) : Candidate D F i j p := by
  refine ⟨v.toPath,?_⟩
  intro a b c lo hi; rw [agree a b (by omega)]; exact v.clear _ _ c lo hi

theorem Prefix.next (g : Prefix D G n) (runs : Runs D) : ∃ F, Prefix D F (n+1) := by
  let F : Paths := fun i j => Classical.choose (g.extend runs i j)
  have agree (i j) : i+j < n → F i j = G i j := (Classical.choose_spec (g.extend runs i j)).1
  refine ⟨F,?_,?_⟩
  · intro i j c less
    have ready := (Classical.choose_spec (g.extend runs i j)).2 c (by omega)
    exact ready.1.replace agree (by omega)
  intro i j c less p candidate
  have ready := (Classical.choose_spec (g.extend runs i j)).2 c (by omega)
  exact ready.2 p (candidate.replace (n := n) (fun _ _ h => (agree _ _ h).symm) (by omega))

theorem Runs.prefix (runs : Runs D) (m : Nat) : ∃ G, Prefix D G m := by
  induction m
  · refine ⟨fun _ _ _ => 0,?_,?_⟩ <;> intro i j c lt <;> have := c.lo <;> have := c.le <;> omega
  rename_i m ih; obtain ⟨G,g⟩ := ih
  simpa using g.next runs

theorem Runs.least (runs : Runs D) : ∃ G, Least D G := by
  obtain ⟨G,g⟩ := runs.prefix (2*D.h).toNat
  have rank {i j} (c : Cell D i j) : i+j < ((2*D.h).toNat : Int) := by
    have := c.hi; have := c.top; omega
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · exact fun c => (g.ready c (rank c)).toPath
  · exact fun c => (g.ready c (rank c)).clear
  intro i j c p path clear
  exact g.least c (rank c) ⟨path,clear⟩

theorem Ordered.runs (g : Ordered D G) : Runs D := by
  intro d _
  refine ⟨fun i => G i (i+d),?_,?_⟩
  · intro i j c disp; rw [show i+d = j by omega]; exact g.path c
  intro i j c prev disp
  rw [show i+d = j by omega,show i-1+d = j-1 by omega]
  exact g.earlier c _ _ prev (by omega) (by omega)

end Pinwheel.Collective.Planar
