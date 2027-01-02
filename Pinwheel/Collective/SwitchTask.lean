import Pinwheel.Collective.SwitchPark
import Pinwheel.Collective.SelfClockCompile

/-! Delete one unused source or identify the remaining permutation. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {g : Nat → Nat}
  {p l₁ l₂ : Script}
  {ys zs : List Nat}

structure Task (K : Nat) (xs : List Nat) (g : Nat → Nat) extends Problem K xs g where
  positive : ∀ i ∈ xs, 0 < i
  moved : ∀ i ∈ xs, g i ≠ i

structure Result (K : Nat) (xs : List Nat) (g : Nat → Nat) (p : Script) : Prop where
  budget : Budget K p xs.length
  length : p.length ≤ 2*xs.length
  active : ∀ i ∈ xs, Choice K p i (g i)
  keep : ∀ i, 0 < i → i ∉ xs → Stable K p i

def Solve (K : Nat) (xs : List Nat) (g : Nat → Nat) := ∃ p, Result K xs g p

def Sub (K : Nat) (xs : List Nat) (g : Nat → Nat) :=
  ∀ ys : List Nat, ys.length < xs.length → Task K ys g → Solve K ys g

def Covered (xs : List Nat) (g : Nat → Nat) :=
  ∀ i ∈ xs, ∃ j ∈ xs, g j = i

theorem Task.restrict (a : Task K xs g) (sub : ys.Sublist xs) : Task K ys g := by
  exact ⟨⟨sub.nodup a.clean,fun i hi => a.index i (sub.subset hi),
    fun i hi => a.target i (sub.subset hi)⟩,fun i hi => a.positive i (sub.subset hi),
    fun i hi => a.moved i (sub.subset hi)⟩

theorem necessary (a : Task K xs g) (hi : i ∈ xs) :
    ¬ xs ⊆ (xs.erase i).map g := by
  intro h
  have m := a.clean.length_le_of_subset h
  rw [List.length_map,List.length_erase_of_mem hi] at m
  have := List.length_pos_of_mem hi
  omega

theorem Covered.inside (b : Covered xs g) (a : Task K xs g) : Inside xs g := by
  intro i hi
  refine ⟨a.moved i hi,Classical.byContradiction ?_⟩
  intro no
  apply necessary a hi
  intro k hk
  obtain ⟨j,hj,rfl⟩ := b k hk
  have ne : j ≠ i := fun e => no (e ▸ hk)
  exact List.mem_map.mpr ⟨j,a.clean.mem_erase_iff.mpr ⟨ne,hj⟩,rfl⟩

theorem Covered.distinct (b : Covered xs g) (a : Task K xs g) : Distinct xs g := by
  intro i hi j hj lt eq
  apply necessary a hi
  intro k hk
  obtain ⟨r,hr,rfl⟩ := b k hk
  apply List.mem_map.mpr
  by_cases e : r = i
  · subst r
    exact ⟨j,a.clean.mem_erase_iff.mpr ⟨Nat.ne_of_gt lt,hj⟩,eq.symm⟩
  · exact ⟨r,a.clean.mem_erase_iff.mpr ⟨e,hr⟩,rfl⟩

theorem leaf (a : Task K xs g) (ih : Sub K xs g) (hi : i ∈ xs)
    (missing : ¬ ∃ j ∈ xs, g j = i) : Solve K xs g := by
  have size : (xs.erase i).length+1 = xs.length := by
    have := List.length_pos_of_mem hi
    rw [List.length_erase_of_mem hi]
    omega
  obtain ⟨p,r⟩ := ih _ (by omega : (xs.erase i).length < xs.length)
    (a.restrict List.erase_sublist)
  refine ⟨p ++ send i (g i),?_,?_,?_,?_⟩
  · exact size ▸ r.budget.seq (send_budget K i (g i))
  · have v := r.length
    rw [List.length_append,send_size]
    split <;> omega
  · intro k hk
    by_cases e : k = i
    · subst k
      have u := r.keep i (a.positive i hi) a.clean.not_mem_erase
      exact u.before (send_choice (a.index i hi) (a.target i hi).2 (Ne.symm (a.moved i hi)))
    · have u := r.active k (a.clean.mem_erase_iff.mpr ⟨e,hk⟩)
      exact u.after (send_other K _ e) (send_other K _ (fun eq => missing ⟨k,hk,eq⟩))
  · intro k pos out
    have u := r.keep k pos (fun h => out (List.mem_of_mem_erase h))
    exact u.seq (send_other K _ (fun e => out (e ▸ hi)))

end Pinwheel.Collective.Switch
