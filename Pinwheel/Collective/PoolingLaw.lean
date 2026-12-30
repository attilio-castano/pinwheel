import Pinwheel.Collective.PoolingCanonical

/-! One question, two contracts, two exact width laws. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

theorem canonical2 (pos : 0 < n) : Cost n k m 2 r true ↔ k^n*(n*m+1) ≤ r := by
  constructor
  · rintro ⟨J,c,cap,bound,ok,share⟩
    have same := share rfl
    exact same.binary (same.emb ok) pos cap bound
  intro size
  refine ⟨_,plain,fit (tests _ _ _) size,?_,reduced.sufficient plain.emb,fun _ => plain.code⟩
  intro x u
  unfold plain bit
  split <;> decide

theorem canonical (pos : 0 < n) (yes : 0 < m) (levels : 3 ≤ t) :
    Cost n k m t r true ↔ k^n*(n*m) ≤ r := by
  constructor
  · rintro ⟨J,c,cap,_,ok,share⟩
    have same := share rfl
    exact same.chains (same.emb ok) pos cap
  intro size
  let j : Fin n × Fin m := (⟨0,pos⟩,⟨0,yes⟩)
  refine ⟨_,stacked,fit (spikes _ _ _) size,?_,reduced.sufficient (stacked.emb j),fun _ => stacked.code⟩
  exact fun _ _ => Nat.lt_of_lt_of_le (level.bound _ _) levels

theorem exampleBounds (r : Nat) :
    (Cost 512 8 2 2 r false ↔ 12288 ≤ r) ∧
    (Cost 512 8 2 3 r false ↔ 8192 ≤ r) ∧
    (Cost 512 8 2 2 r true ↔ 1025*8^512 ≤ r) ∧
    (Cost 512 8 2 3 r true ↔ 2^1546 ≤ r) := by
  refine ⟨decoded2 (by decide),decoded (by decide) (by decide) (by decide),?_,?_⟩
  · rw [canonical2 (by decide),show 8^512*(512*2+1) = 1025*8^512 by decide +kernel]
  rw [canonical (by decide) (by decide) (by decide)]
  rw [show 8^512*(512*2) = 2^1546 by decide +kernel]

end Pinwheel.Collective.Pooling
