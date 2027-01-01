import Pinwheel.Collective.AdmitFirst

/-! First blocker indices are encoded simultaneously by the private guard clocks. -/
namespace Pinwheel.Collective.Admit

open Inhibit

variable {i j k m n t b : Nat} {e : Graph} {r : Request}
  {g : Group Nat} {h : List Nat} {s : States Nat}

theorem stepPrice (e : Graph) (r : Request) (i : Nat) (here : allJobs g (n+1)) :
    let x := play g initial (slots e r n)
    let y := play g initial (slots e r (n+1))
    y.relayHits i = x.relayHits i + (!blocked e (greedy e r n) i).toNat ∧
    y.detectorHits i = x.detectorHits i + (blocked e (greedy e r (n+1)) i).toNat := by
  have previous : allJobs g n := fun j lt => here j (by omega)
  have before := result e r previous i
  have after := result e r here i
  rw [slots_next,concat] at after ⊢
  simp only [chain,plus,play,creditR,creditD,Nat.add_zero] at after ⊢
  rw [after]
  simp [listens,job,before]

theorem bills (e : Graph) (r : Request) (i : Nat) (here : allJobs g n) :
    let x := play g initial (slots e r n)
    x.relayHits i = min n (first e r i n + 1) ∧ x.detectorHits i = n-first e r i n := by
  induction n
  · simp [play,slots]
  rename_i n ih
  have old := ih (fun j lt => here j (by omega))
  obtain ⟨R,D⟩ := stepPrice e r i here
  dsimp only
  rw [R,D,old.1,old.2,first]
  cases c : blocked e (greedy e r n) i
  · have a := (sentinel e r i n).mpr c
    cases blocked e (greedy e r (n+1)) i <;> simp [a]
  · have a := (deadline e r i n).mpr c
    rw [persists c]
    simp
    omega

theorem capacity (e : Graph) (r : Request) (n : Nat) :
    active (plan e r n) = n ∧ (plan e r n).length = n+1 := by
  simp [active,plan,slots,reset,List.countP_map,Function.comp_def,job]

theorem planBills (e : Graph) (r : Request) (i : Nat) (here : allJobs g n) :
    let x := play g initial (plan e r n)
    x.relayHits i = min n (first e r i n + 1) ∧ x.detectorHits i = n-first e r i n := by
  unfold plan
  rw [concat]
  simp only [chain,play,plus,creditR,creditD,(quiet g _ reset rfl).1,Nat.add_zero]
  simpa [listens,reset,muted,initial] using bills e r i here

end Pinwheel.Collective.Admit
