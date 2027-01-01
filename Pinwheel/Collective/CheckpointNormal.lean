import Pinwheel.Collective.CheckpointFailure

/-! Exact normal form for a final relay charge promised to be zero or one. -/
namespace Pinwheel.Collective.Checkpoint

variable {α : Type} {v : Test} {vs : List Test} {bs cs : List Bool}
  {f : α → Result} {fs : List (α → Result)} {xs : List α} {n : Nat}

theorem budget (e : Fits (f::fs)) {x : α} (p : (f x).pass = true) (l : xs.length = fs.length) :
    (f x).paid + (readAll fs xs).paid ≤ 1 := by
  simpa [readAll,link,p] using e (x::xs) (congrArg Nat.succ l)

theorem bitOf (u : n ≤ 1) : n = (decide (n = 1)).toNat := by
  rcases (show n = 0 ∨ n = 1 by omega) with h|h <;> rw [h] <;> rfl

theorem normal (u : ∀ f ∈ fs, uniform f) (e : Fits fs) : Normal fs := by
  induction fs
  · exact ⟨[],rfl,fun _ _ => rfl⟩
  rename_i f fs ih
  by_cases z : ∃ x, (f x).pass = true ∧ ∃ ys, ys.length = fs.length ∧ 0 < (readAll fs ys).paid
  · obtain ⟨a,p,ys,l,q⟩ := z
    have fit : Fits fs := by
      intro xs h
      have v := budget e p h
      omega
    obtain ⟨ps,n,w⟩ := ih (fun v h => u _ (List.mem_cons_of_mem _ h)) fit
    obtain ⟨m,t⟩ := u f List.mem_cons_self
    refine ⟨⟨fun y => (f y).pass,decide (m = 1)⟩ :: ps,congrArg Nat.succ n,?_⟩
    intro xs r
    have b := e xs r
    cases xs
    · simp at r
    rename_i x xs
    rw [readAll,link] at b ⊢
    rw [decideAt]
    cases k : (f x).pass
    · have h := t x k
      have c : m ≤ 1 := by simpa [h,k] using b
      simpa only [k,h,Bool.false_eq_true,if_false] using bitOf c
    · have h := budget e k l
      have unpaid : (f x).paid = 0 := by omega
      simpa [k,unpaid] using w xs (Nat.succ.inj r)
  · exact ends z e

def priceList (rs : List (List Test × (α → List Bool))) :=
  rs.map fun v x => row v.1 (v.2 x)

theorem exactForm (rs : List (List Test × (α → List Bool))) (h : Fits (priceList rs)) :
    Normal (priceList rs) := by
  apply normal _ h
  intro f u
  obtain ⟨⟨vs,w⟩,_,rfl⟩ := List.mem_map.mp u
  exact samePrice vs w

end Pinwheel.Collective.Checkpoint
