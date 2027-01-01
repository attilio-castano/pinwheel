import Pinwheel.Collective.ValuationGauge

/-! Compile each chain by putting its finite differences in consecutive slots. -/
namespace Pinwheel.Collective.Valuation

open Assignment (Plan score evaluate)
variable {α : Type} {xs ys zs : List Nat} {bs cs : List Bool} {ms : List (List Bool)}
  {d k n x y a b i j : Nat}
variable {p : Gauge α} {f : List Nat → α} {r : Nat → α}

theorem tick (v : Bool) : List.countP id [v] = v.toNat := by
  cases v <;> rfl

theorem step (h : x < bs.length) : score bs (x+1) = score bs x + bs[x].toNat := by
  unfold score
  rw [List.take_succ_eq_append_getElem h,List.countP_append,tick]

theorem grow (e : bs.length = d) (b : Bool) :
    score (bs ++ [b]) (d+1) = score bs d + b.toNat := by
  unfold score
  rw [List.take_of_length_le (by simp [e]),List.take_of_length_le (Nat.le_of_eq e),
    List.countP_append,tick]

theorem chain (v : Rises p d r) (a : Bool) :
    ∃ bs : List Bool, bs.length = d ∧ ∀ x, 1 ≤ x → x ≤ d →
      p.plus (r x) (p.value a.toNat) = p.plus (r 1) (p.value (score bs x)) := by
  induction d
  · exact ⟨[],rfl,by intros; omega⟩
  rename_i d ih
  by_cases h : d = 0
  · subst d
    refine ⟨[a],rfl,?_⟩
    intro x l u
    rw [show x = 1 by omega,score,List.take_of_length_le (by simp),tick]
  obtain ⟨bs,e,g⟩ := ih (fun x l u => v x l (by omega))
  obtain ⟨b,z⟩ := v d (by omega) (by omega)
  refine ⟨bs++[b],by simp [e],?_⟩
  intro x l u
  rcases Nat.eq_or_lt_of_le u with rfl|m
  · rw [grow e,z,p.linear,p.exchange,g d (by omega) (by omega),p.assoc]
  · rw [score,List.take_append_of_le_length (by omega)]
    exact g x l (by omega)

end Pinwheel.Collective.Valuation
