import Pinwheel.Collective.FutureUniverse

/-! Admit any meet-closed subset of raw words. The cheapest such
presentation can use the order embedding budget. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}
variable {u v : I → Nat} {d : (I → Nat) → A}

structure Partial (L : Order A) (d : (I → Nat) → A) (allow : (I → Nat) → Prop)
    (k : Nat) : Prop where
  fit : ∀ u, allow u → Legal k u
  onto : ∀ y, ∃ u, allow u ∧ d u = y
  closed : ∀ u v, allow u → allow v →
    allow (combine u v) ∧ d (combine u v) = L.meet (d u) (d v)

variable {allow : (I → Nat) → Prop}

theorem Partial.low (r : Partial L d allow k) (x : A) (s : List I) :
    ∃ u, allow u ∧ d u = x ∧ ∀ i ∈ s, ∀ v, allow v → d v = x → u i ≤ v i := by
  induction s
  · obtain ⟨u,on,eq⟩ := r.onto x
    exact ⟨u,on,eq,by simp⟩
  rename_i i s ih
  obtain ⟨u,on,eq,best⟩ := ih
  obtain ⟨_,⟨v,ok,h,rfl⟩,min⟩ := leastOf (fun n => ∃ v, allow v ∧ d v = x ∧ v i = n)
    (u i) ⟨u,on,eq,rfl⟩
  obtain ⟨hit,merged⟩ := r.closed u v on ok
  rw [eq,h,L.absorb (L.refl _)] at merged
  refine ⟨_,hit,merged,?_⟩
  intro j mem w yes hx
  rcases List.mem_cons.mp mem with rfl|mem
  · exact Nat.le_trans (Nat.min_le_right _ _) (min _ ⟨w,yes,hx,rfl⟩)
  exact Nat.le_trans (Nat.min_le_left _ _) (best j mem w yes hx)

theorem Partial.embed (r : Partial L d allow k) (finite : FinitePins I) :
    ∃ e : A → I → Nat, Levels e (k+1) ∧ Embeds e L.le := by
  obtain ⟨s,all⟩ := finite
  obtain ⟨e,law⟩ := axiomOfChoice (fun x => r.low x s)
  refine ⟨e,fun x i => Nat.lt_succ_of_le (r.fit _ (law x).1 i),?_⟩
  intro x y
  obtain ⟨on,eq⟩ := r.closed _ _ (law x).1 (law y).1
  rw [(law x).2.1,(law y).2.1] at eq
  constructor
  · intro le i
    have low := (law x).2.2 i (all i) _ on (eq.trans (L.absorb le))
    exact Nat.le_trans low (Nat.min_le_right _ _)
  intro le
  have same : combine (e x) (e y) = e x := funext (fun i => Nat.min_eq_left (le i))
  rw [same,(law x).2.1] at eq
  exact eq.symm ▸ L.right x y

end Pinwheel.Collective.Future
