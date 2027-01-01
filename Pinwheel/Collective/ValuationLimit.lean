import Pinwheel.Collective.ValuationClosure

/-! Every direct listener has zero mixed differences and pays at most once per extra cell. -/
namespace Pinwheel.Collective.Valuation

open Assignment (Plan score evaluate)
variable {α : Type} {xs ys zs : List Nat} {bs cs : List Bool} {ms : List (List Bool)}
  {d k n x y a b i j : Nat}
variable {p : Gauge α} {f : List Nat → α} {r : Nat → α}

theorem two : score bs x + score bs y = score bs (min x y) + score bs (max x y) := by
  rcases Nat.le_total x y with h|h
  · rw [Nat.min_eq_left h,Nat.max_eq_right h]
  · rw [Nat.min_eq_right h,Nat.max_eq_left h,Nat.add_comm]

theorem area (h : xs.length = ys.length) : evaluate ms xs + evaluate ms ys =
    evaluate ms (low xs ys) + evaluate ms (high xs ys) := by
  induction ms generalizing xs ys
  · simp [evaluate]
  rename_i bs ms ih
  cases xs
  · cases ys <;> simp [low,high,evaluate] at h ⊢
  rename_i x xs
  cases ys
  · simp at h
  rename_i y ys
  specialize ih (Nat.succ.inj h)
  have z := two (bs:=bs) (x:=x) (y:=y)
  simp only [low,high,List.zipWith_cons_cons,charge] at ih ⊢
  omega

theorem base : evaluate ms (flat 1 k) ≤ k := by
  induction k generalizing ms
  · simp [evaluate,flat]
  rename_i k ih
  cases ms
  · simp [evaluate]
  rename_i bs ms
  specialize ih (ms:=ms)
  have u : score bs 1 ≤ 1 := Nat.le_trans List.countP_le_length (List.length_take_le ..)
  change evaluate (bs::ms) (1 :: flat 1 k) ≤ k+1
  rw [charge]
  omega

theorem Computes.cost (h : Computes p k d f) (a : 1 ≤ d) : ∃ n ≤ k, f (flat 1 k) = p.value n := by
  obtain ⟨ms,_,m⟩ := h
  exact ⟨_,base,m _ (flatShape (Nat.le_refl _) a)⟩

theorem Computes.rises (h : Computes p k d f) : Steps p k d f := by
  obtain ⟨ms,w,m⟩ := h
  intro i j e x l u
  subst k
  obtain ⟨b,z⟩ := axisStep w u
  refine ⟨b,?_⟩
  dsimp only
  rw [m _ (axisShape (by omega) (by omega)),m _ (axisShape l (by omega)),z,p.linear]

theorem Computes.modular (h : Computes p k d f) : Modular p k d f := by
  obtain ⟨ms,_,m⟩ := h
  intro xs ys a b
  obtain ⟨u,v⟩ := corners a b
  rw [m _ a,m _ b,m _ u,m _ v,←p.linear,←p.linear,area (a.1.trans b.1.symm)]

theorem characterize (a : 1 ≤ d) : Computes p k d f ↔
    Modular p k d f ∧ Steps p k d f ∧ ∃ n ≤ k, f (flat 1 k) = p.value n := by
  exact ⟨fun h => ⟨h.modular,h.rises,h.cost a⟩,fun ⟨v,z,q⟩ => synthesis a v z q⟩

end Pinwheel.Collective.Valuation
