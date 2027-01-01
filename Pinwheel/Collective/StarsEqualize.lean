import Pinwheel.Collective.StarsMove

/-! Among schedules with a prescribed number of rows and letters
there is always a balanced one attaining at least the same capacity. -/
namespace Pinwheel.Collective.Stars

variable {u v m n a b d : Nat} {i j k : Int} {w xs ys : List Nat} {s t : Nat}

def Improves (xs ys : List Nat) :=
  xs.length = ys.length ∧ xs.sum = ys.sum ∧ NoLarger xs ys

theorem better_perm (p : xs.Perm ys) : Improves xs ys := by
  exact ⟨p.length_eq,income p,fun _ => Nat.le_of_eq (permuted p)⟩

theorem Improves.trans (p : Improves w xs) (q : Improves xs ys) : Improves w ys := by
  exact ⟨p.1.trans q.1,p.2.1.trans q.2.1,fun i => Nat.le_trans (p.2.2 i) (q.2.2 i)⟩

theorem spread_out (h : ¬Even w) :
    ∃ u v xs, v ≤ u ∧ w.Perm ((u+2)::v::xs) := by
  simp [Even] at h
  obtain ⟨b,m,v,e,q⟩ := h
  have d : v ≠ b := by omega
  have f := (List.mem_erase_of_ne d).mpr e
  refine ⟨b-2,v,(w.erase b).erase v,by omega,?_⟩
  rw [show b-2+2 = b by omega]
  exact (List.perm_cons_erase m).trans ((List.perm_cons_erase f).cons b)

theorem flatten (h : ¬Even w) :
    ∃ xs, Improves w xs ∧ potential xs < potential w := by
  obtain ⟨u,v,ds,q,p⟩ := spread_out h
  refine ⟨(u+1)::(v+1)::ds,(better_perm p).trans ⟨rfl,?_,exchange q⟩,?_⟩
  · simp only [List.sum_cons]
    omega
  have y : potential w = potential ((u+2)::v::ds) := income (p.map _)
  rw [y]
  exact saving q

theorem balance (w : List Nat) : ∃ xs, Improves w xs ∧ Even xs := by
  suffices ∀ n, ∀ ys, potential ys = n → ∃ xs, Improves ys xs ∧ Even xs from this _ w rfl
  intro n
  induction n using Nat.strongRecOn
  rename_i n ih
  intro ys h
  by_cases q : Even ys
  · exact ⟨ys,better_perm (List.Perm.refl _),q⟩
  obtain ⟨t,p,b⟩ := flatten q
  obtain ⟨xs,e,m⟩ := ih (potential t) (by omega) t rfl
  exact ⟨xs,p.trans e,m⟩

end Pinwheel.Collective.Stars
