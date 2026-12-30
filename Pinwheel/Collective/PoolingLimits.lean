import Pinwheel.Collective.PoolingProbe

/-! Binary coding needs one coordinate for every demand and
every approval. In any chains, approvals alone still force one each. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

def jump (e : Plan n k m → I → Nat) (two : 2 ≤ k) (u : Key n k m) (l : I) :=
  e (deny u) l < e (probe two u) l

def approve (s : Point n k m) : Key n k m := (s.1,s.2.1,some s.2.2)

variable {u v : Key n k m} {l : I} {two : 2 ≤ k}

theorem Embeds.jumpAt (emb : Embeds e incl) (two : 2 ≤ k) (u : Key n k m) :
    ∃ l, jump e two u l := by
  have no : ¬incl (probe two u) (deny u) := fun h => excluded.mp h (engaged two u)
  obtain ⟨l,breaks⟩ := not_forall.mp (fun order => no ((emb _ _).mpr order))
  exact ⟨l,Nat.lt_of_not_le breaks⟩

theorem jump.cross (emb : Embeds e incl) (cap : Levels e 2) (p : jump e two u l) (q : jump e two v l) :
    has (probe two u) v := by
  apply byContradiction
  intro no
  have low := (emb _ _).mp (excluded.mpr no) l
  have fit := cap (probe two v) l
  unfold jump at *
  omega

theorem Embeds.binary (emb : Embeds e incl) (two : 2 ≤ k) (cap : Levels e 2)
    (size : Few (fun _ : I => True) r) : n*k*(m+1) ≤ r := by
  apply count (keys _ _ _) size _ (emb.jumpAt two)
  intro x y l p q
  exact probe.unique two (jump.cross emb cap p q) (jump.cross emb cap q p)

theorem Embeds.chains (emb : Embeds e incl) (two : 2 ≤ k)
    (size : Few (fun _ : I => True) r) : n*k*m ≤ r := by
  apply count (points _ _ _) size (fun s => jump e two (approve s)) (fun s => emb.jumpAt two _)
  intro x y l p q
  apply byContradiction
  intro diff
  have lr := (emb _ _).mp (excluded.mpr (fun yes => diff (grant.eq two x y yes))) l
  have rl := (emb _ _).mp (excluded.mpr (fun yes => diff (grant.eq two y x yes).symm)) l
  unfold jump approve at *
  omega

end Pinwheel.Collective.Pooling
