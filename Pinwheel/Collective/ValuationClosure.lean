import Pinwheel.Collective.ValuationSynthesis

/-! Staircases are closed under taking the smaller and the larger level at each rank. -/
namespace Pinwheel.Collective.Valuation

open Assignment (Plan score evaluate)
variable {α : Type} {xs ys zs : List Nat} {bs cs : List Bool} {ms : List (List Bool)}
  {d k n x y a b i j : Nat}
variable {p : Gauge α} {f : List Nat → α} {r : Nat → α}

variable {w : Nat → Nat → Nat}

theorem cell (h : x ∈ xs.zipWith w ys) : ∃ a ∈ xs, ∃ b ∈ ys, x = w a b := by
  induction xs generalizing ys
  · simp at h
  rename_i a xs ih
  cases ys
  · simp at h
  rename_i b ys
  rw [List.zipWith_cons_cons] at h
  rcases List.mem_cons.mp h with rfl|m
  · exact ⟨_,List.mem_cons_self,_,List.mem_cons_self,rfl⟩
  · obtain ⟨u,p,v,q,e⟩ := ih m
    exact ⟨u,List.mem_cons_of_mem _ p,v,List.mem_cons_of_mem _ q,e⟩

theorem parallel (a : Assignment.Ordered xs) (b : Assignment.Ordered ys)
    (m : ∀ i j x y, i ≤ x → j ≤ y → w i j ≤ w x y) : Assignment.Ordered (xs.zipWith w ys) := by
  induction xs generalizing ys
  · simp [Assignment.Ordered]
  rename_i x xs ih
  cases ys
  · simp [Assignment.Ordered]
  rename_i y ys
  rw [List.zipWith_cons_cons]
  refine List.pairwise_cons.mpr ⟨?_,ih a.tail b.tail⟩
  intro z h
  obtain ⟨u,p,v,q,rfl⟩ := cell h
  exact m _ _ _ _ ((List.pairwise_cons.mp a).1 _ p) ((List.pairwise_cons.mp b).1 _ q)

theorem closed (a : Shape k d xs) (b : Shape k d ys)
    (m : ∀ i j x y, i ≤ x → j ≤ y → w i j ≤ w x y) (r : ∀ i, w i i = i) :
    Shape k d (xs.zipWith w ys) := by
  refine ⟨by simp [a.1,b.1],parallel a.2.1 b.2.1 m,?_⟩
  intro z h
  obtain ⟨u,p,v,q,rfl⟩ := cell h
  obtain ⟨e,f⟩ := a.2.2 u p
  obtain ⟨g,t⟩ := b.2.2 v q
  exact ⟨by simpa [r] using m 1 1 u v e g,by simpa [r] using m u v d d f t⟩

theorem corners (a : Shape k d xs) (b : Shape k d ys) :
    Shape k d (low xs ys) ∧ Shape k d (high xs ys) := by
  exact ⟨closed (w:=min) a b (by intros; omega) (by simp),
    closed (w:=max) a b (by intros; omega) (by simp)⟩

theorem axisShape (x1 : 1 ≤ x) (xd : x ≤ d) : Shape (i+j+1) d (axis i j d x) := by
  induction i
  · have u : Shape j d (flat d j) := flatShape (by omega) (Nat.le_refl _)
    change Shape (0+j+1) d (x :: flat d j)
    rw [Nat.zero_add]
    refine ⟨congrArg Nat.succ u.1,List.pairwise_cons.mpr ⟨?_,u.2.1⟩,?_⟩
    · intro y m
      rw [(List.mem_replicate.mp m).2]
      exact xd
    · intro y m
      rcases List.mem_cons.mp m with rfl|l
      · exact ⟨x1,xd⟩
      · exact u.2.2 y l
  rename_i i ih
  rw [Nat.succ_add]
  exact ih.beginWith (by omega)

theorem Panel.tail (h : Panel (k+1) d (bs::ms)) : Panel k d ms := by
  exact ⟨Nat.succ.inj h.1,fun v m => h.2 v (List.mem_cons_of_mem _ m)⟩

theorem axisStep (s : Panel (i+j+1) d ms) (u : x < d) :
    ∃ b : Bool, evaluate ms (axis i j d (x+1)) = evaluate ms (axis i j d x) + b.toNat := by
  induction i generalizing ms
  · rw [Nat.zero_add] at s
    cases ms
    · exact (Nat.succ_ne_zero j s.1.symm).elim
    rename_i bs ms
    have l : x < bs.length := by rw [s.2 _ List.mem_cons_self]; exact u
    refine ⟨bs[x],?_⟩
    change evaluate (bs::ms) ((x+1)::flat d j) = evaluate (bs::ms) (x::flat d j) + _
    rw [charge,charge,step l]
    omega
  rename_i i ih
  rw [Nat.succ_add] at s
  cases ms
  · exact (Nat.succ_ne_zero _ s.1.symm).elim
  rename_i bs ms
  obtain ⟨b,h⟩ := ih s.tail
  refine ⟨b,?_⟩
  change evaluate (bs::ms) (1::axis i j d (x+1)) = evaluate (bs::ms) (1::axis i j d x) + _
  rw [charge,charge,h,Nat.add_assoc]

end Pinwheel.Collective.Valuation
