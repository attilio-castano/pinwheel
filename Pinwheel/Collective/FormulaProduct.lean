import Pinwheel.Collective.FormulaSelector

/-! Conjoin two tests on independent private data. The two
nonzero parts form a grid. Collapse all other inputs to one point. -/
namespace Pinwheel.Collective.Formula

open Classical Conversation Crossing

variable {A B X : Type} {v w : Bool} {n m : Nat}
variable {f : Query A} {g : Query B} {p : Index A} {q : Index B}

def both (f : Query A) (g : Query B) : Query (A × B) :=
  fun x y => f x.1 y.1 ∧ g x.2 y.2

noncomputable def block (p : Index A) (q : Index B) (v w : Bool) :=
  grid (p.live v) (q.live w)

noncomputable def pair (p : Index A) (q : Index B) (v w : Bool) : Index (A × B) :=
  let live := block p q v w
  ⟨(p.zero,q.zero),
    fun x => if (p.norm x.1,q.norm x.2) ∈ live then (p.norm x.1,q.norm x.2) else (p.zero,q.zero),
    if v && w then live else (p.zero,q.zero) :: live⟩

variable {x y : A × B}
variable (u : Exact f p v) (z : Exact g q w)

include u z

theorem block.zero : (p.zero,q.zero) ∈ block p q v w ↔ (v && w) = true := by
  rw [block,grid.mem,u.zero,z.zero,Bool.and_eq_true]

theorem block.unique : (block p q v w).Nodup := by
  exact grid.unique u.nodup z.nodup

theorem block.full (h : (v && w) = true) (x : A × B) :
    (p.norm x.1,q.norm x.2) ∈ block p q v w := by
  obtain ⟨rfl,rfl⟩ := Bool.and_eq_true_iff.mp h
  exact grid.mem.mpr ⟨u.trim _,z.trim _⟩

omit u z in
theorem pair.live (p : Index A) (q : Index B) (v w : Bool) : (pair p q v w).live (v && w) = block p q v w := by
  unfold Index.live pair
  split
  · rfl
  simp

omit z in
theorem Exact.liveOn {x y : A} (yes : f x y) : p.norm y ∈ p.live v := by
  apply byContradiction
  intro lost
  obtain ⟨bad,eq⟩ := u.drop _ lost
  have ok := (u.reduce x y).mpr yes
  rw [eq,u.base,bad] at ok
  contradiction

theorem pair.reduce (x y : A × B) :
    both f g x ((pair p q v w).norm y) ↔ both f g x y := by
  unfold pair
  simp only
  split
  · exact and_congr (u.reduce _ _) (z.reduce _ _)
  rename_i no
  have void : (v && w) ≠ true := fun yes => no (block.full u z yes y)
  simp only [both,u.base,z.base,← Bool.and_eq_true,void,Bool.false_eq_true,false_iff]
  intro ok
  apply no
  exact grid.mem.mpr ⟨u.liveOn ok.1,z.liveOn ok.2⟩

theorem pair.unique : (pair p q v w).reps.Nodup := by
  simp only [pair]
  split
  · exact block.unique u z
  rename_i no
  exact List.nodup_cons.mpr ⟨fun mem => no ((block.zero u z).mp mem),block.unique u z⟩

theorem pair.zero : (pair p q v w).zero ∈ (pair p q v w).reps := by
  simp only [pair]
  split
  · exact (block.zero u z).mpr (by assumption)
  exact List.mem_cons_self ..

theorem pair.trim (x : A × B) : (pair p q v w).norm x ∈ (pair p q v w).reps := by
  simp only [pair]
  split
  · rename_i active; split
    · assumption
    exact (block.zero u z).mpr active
  split
  · exact List.mem_cons_of_mem _ (by assumption)
  exact List.mem_cons_self ..

theorem pair.atLive (y : A × B) (on : y ∈ block p q v w) (x : A × B) :
    (pair p q v w).norm x = y ↔ p.norm x.1 = y.1 ∧ q.norm x.2 = y.2 := by
  simp only [pair]
  split
  · exact Prod.ext_iff
  rename_i no
  have out : (p.zero,q.zero) ∉ block p q v w := fun mem => no (block.full u z ((block.zero u z).mp mem) x)
  constructor
  · intro eq; exact False.elim (out (eq.symm ▸ on))
  rintro ⟨left,right⟩
  exact False.elim (no ((Prod.ext left right : (p.norm x.1,q.norm x.2) = y).symm ▸ on))

theorem pair.fixed (x : A × B) (mem : x ∈ (pair p q v w).reps) : (pair p q v w).norm x = x := by
  by_cases hit : x ∈ block p q v w
  · obtain ⟨a,b⟩ := grid.mem.mp hit
    exact (pair.atLive u z _ hit _).mpr ⟨u.active _ a,z.active _ b⟩
  simp only [pair] at mem
  split at mem
  · contradiction
  have eq := (List.mem_cons.mp mem).resolve_right hit
  subst x
  simp [pair,u.fixed _ u.mem,z.fixed _ z.mem]

end Pinwheel.Collective.Formula
