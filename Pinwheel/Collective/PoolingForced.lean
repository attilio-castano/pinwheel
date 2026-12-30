import Pinwheel.Collective.PoolingPath

/-! Every atom and every one-grant extension needs a strict rise.
Distinct paths cannot share it even if many levels are available. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}
variable {p q : Fin n → Fin k} {j : Fin n × Fin m}

variable {u v : Option (Fin n × Fin m)} {l : I}

def rise (e : Plan n k m → I → Nat) (z : Test n k m) (l : I) :=
  e (prior z.1 z.2) l < e (raised z.1 z.2) l

theorem raised.ask (p : Fin n → Fin k) (u : Option (Fin n × Fin m)) :
    (raised p u).ask i b ↔ p i = b := by
  cases u
  · exact atom.ask _
  exact ⟨And.right,fun eq => ⟨fun _ => ⟨_,rfl⟩,eq⟩⟩

theorem Embeds.riseAt (emb : Embeds e incl) (pos : 0 < n) (z : Test n k m) :
    ∃ j, rise e z j := by
  have no : ¬ incl (raised z.1 z.2) (prior z.1 z.2) := by
    rcases z with ⟨p,_|s⟩ <;> intro sub
    · exact (sub.1 ⟨0,pos⟩ _ ((atom.ask _).mpr rfl)).2
    exact atom.off p (added.test.mp sub).2
  obtain ⟨i,fail⟩ := not_forall.mp (fun yes => no ((emb _ _).mpr yes))
  exact ⟨i,Nat.lt_of_not_le fail⟩

theorem raised.empty (diff : p ≠ q) (u v : Option (Fin n × Fin m)) :
    incl (common (raised p u) (raised q v)) (Pooling.empty _ _ _) := by
  let z := common (raised p u) (raised q v)
  have off (i b) (on : z.ask i b) : False := by
    apply diff; funext j
    obtain ⟨c,mem⟩ := z.live on j
    have left := (raised.ask p u).mp (mem.2.1)
    have right := (raised.ask q v).mp (mem.2.2)
    exact left.trans right.symm
  exact ⟨fun i b h => False.elim (off i b h),fun i b _ h => False.elim (off i b (z.includes h))⟩

theorem rise.path (c : Canon e) (emb : Embeds e incl) (s : rise e (p,u) l)
    (t : rise e (q,v) l) : p = q := by
  apply byContradiction
  intro diff
  have small := (emb _ _).mp (raised.empty diff u v) l
  have a := (emb _ _).mp (empty.le (prior p u)) l
  have b := (emb _ _).mp (empty.le (prior q v)) l
  rw [c] at small
  simp only [rise] at s t
  omega

theorem rise.grant {o : Fin n × Fin m} (c : Canon e) (emb : Embeds e incl)
    (s : rise e (p,some j) l) (t : rise e (p,some o) l) : j = o := by
  apply byContradiction
  intro diff
  have sub : incl (common (added p j) (added p o)) (atom p m) := by
    rw [atom,tidy.bound]; constructor
    · exact fun _ _ on => on.2.1.2
    intro i b a on; exact diff (on.2.2.1.2.2.trans on.2.2.2.2.2.symm)
  have small := (emb _ _).mp sub l
  rw [c] at small
  simp only [rise,prior,raised] at s t
  omega

end Pinwheel.Collective.Pooling
