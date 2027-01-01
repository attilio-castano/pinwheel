import Pinwheel.Collective.FlowLastQuestion
import Pinwheel.Collective.FlowTwoOrders

/-! Every injective transition between consecutive retirements pays one
unit of the deviation bound, including a phase starting blocked. -/
namespace Pinwheel.Collective.Flow.Four

open Screen Colors

variable {n : Nat} {g : List (Fin n)} {f : SetOf n → SetOf n}
  {w v : List (Cmd (Fin n))} {x : SetOf n} {b : Bool}

def keptAtCut (g : List (Fin n)) (b : Bool) (w : List (Cmd (Fin n))) (x : SetOf n) :=
  (front g b w x).2

def membership (g : List (Fin n)) (b : Bool) (w : List (Cmd (Fin n))) (x : SetOf n) :=
  (front g b w x).1

theorem phase_cost (c : Covers g) (h : Cmd.retire ∉ w)
    (u : Function.Injective (keptAtCut g b w)) : Near (keptAtCut g b w) 1 := by
  obtain ⟨l,r,rfl,y,z⟩ := divide g h
  have a : ∀ x, extreme (front g b l x) := by
    intro x
    rcases z with m|z
    · subst l
      exact starts
    exact z _
  have k : Function.Injective (front g b l) := by
    intro x y e
    apply u
    simp only [keptAtCut,front,List.foldl_append]
    exact congrArg (fun v => (r.foldl (next g) v).2) e
  have nr : Cmd.retire ∉ l := fun p => h (List.mem_append_left _ p)
  have q (x) : path g (menus r) (later r) (front g b l x).1 (keptAtCut g b (l++r) x) := by
    rw [keptAtCut,front,front,List.foldl_append]
    exact branch c y (a x)
  apply paths_near (w:=menus r) (v:=later r) c u
  constructor
  · intro x m
    have t := q x
    rwa [front_ok nr k a m] at t
  intro j
  obtain ⟨x,rfl⟩ := onto u j
  exact ⟨_,q x⟩

theorem end_cost (h : Cmd.retire ∉ w) (u : Function.Injective (membership g b w)) :
    Near (membership g b w) 0 := by
  apply monotone_near u
  intro x i e
  rcases jump (g:=g) (s:=start b x) h with m|m <;> rw [membership,front,m]
  · exact e
  rfl

def retirements {ι : Type} : List (Cmd ι) → Nat
  | [] => 0
  | .retire :: w => retirements w + 1
  | _ :: w => retirements w

theorem decompose : membership g b (v ++ .retire :: w) =
    membership g true w ∘ keptAtCut g b v := by
  funext x
  rw [membership,front,List.foldl_append,List.foldl_cons]
  rfl

theorem skip (h : Cmd.retire ∉ w) : retirements w = 0 := by
  induction w
  · rfl
  rename_i p w ih
  simp at h
  cases p <;> simp [retirements,ih h.2] at *

theorem added (h : Cmd.retire ∉ v) : retirements (v ++ .retire :: w) = 1 + retirements w := by
  induction v
  · simp [retirements,Nat.add_comm]
  rename_i p v ih
  obtain ⟨e,m⟩ := not_or.mp (mt List.mem_cons.mpr h)
  cases p <;> simp [retirements,ih m] at *

theorem cut (h : Cmd.retire ∈ w) :
    ∃ l r, w = l ++ Cmd.retire :: r ∧ Cmd.retire ∉ l := by
  induction w
  · contradiction
  rename_i a w ih
  by_cases q : a = Cmd.retire
  · subst a
    exact ⟨[],w,rfl,by simp⟩
  obtain ⟨l,r,e,m⟩ := ih ((List.mem_cons.mp h).resolve_left (Ne.symm q))
  exact ⟨a::l,r,by rw [e]; rfl,by simp [Ne.symm q,m]⟩

theorem costs (c : Covers g) (u : Function.Injective (membership g b w)) :
    Near (membership g b w) (retirements w) := by
  induction k : retirements w generalizing w b
  · by_cases h : Cmd.retire ∈ w
    · obtain ⟨l,r,rfl,nr⟩ := cut h
      rw [added nr] at k
      omega
    exact end_cost h u
  rename_i r ih
  have h : Cmd.retire ∈ w := Classical.byContradiction (fun e => by rw [skip e] at k; omega)
  obtain ⟨l,t,rfl,nr⟩ := cut h
  rw [decompose] at u ⊢
  rw [added nr] at k
  have a : Function.Injective (keptAtCut g b l) := by
    intro x y e
    exact u (congrArg (membership g true t) e)
  have d : Function.Injective (membership g true t) := by
    intro x y e
    obtain ⟨p,rfl⟩ := onto a x
    obtain ⟨q,rfl⟩ := onto a y
    exact congrArg (keptAtCut g b l) (u e)
  rw [Nat.add_comm]
  exact (phase_cost c nr a).trans (ih d (by omega)) a

end Pinwheel.Collective.Flow.Four
