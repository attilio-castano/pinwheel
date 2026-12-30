import Pinwheel.Collective.PoolingLimits

/-! One binary observation per flag or one three-level observation
per approval. Only the first option needs to carry the demand bit. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

noncomputable def bit (a : Prop) : Nat := if a then 1 else 0
noncomputable def level (p q : Prop) : Nat := if q then 2 else bit p

noncomputable def raw (x : Plan n k m) (u : Key n k m) := bit (has x u)

noncomputable def timed (a : Fin m) (x : Plan n k m) (s : Point n k m) :=
  level (x.ask s.1 s.2.1 ∧ s.2.2 = a) (x.grant s.1 s.2.1 s.2.2)

theorem bit.le {p q : Prop} : bit p ≤ bit q ↔ (p → q) := by
  unfold bit
  split <;> split <;> simp_all

theorem level.bound (p q : Prop) : level p q < 3 := by
  unfold level bit
  split <;> try split
  all_goals decide

theorem level.le {p q u v : Prop} (low : p → u) (high : q → v) : level p q ≤ level u v := by
  unfold level bit
  split <;> split <;> grind

theorem level.top {p q u v : Prop} (le : level p q ≤ level u v) : q → v := by
  unfold level bit at le
  split at le <;> grind

theorem level.pass {p q u v : Prop} (le : level p q ≤ level u v) (vu : v → u) : p → u := by
  unfold level bit at le
  split at le <;> grind

theorem raw.emb : Embeds (raw (n := n) (k := k) (m := m)) incl := by
  intro x y
  constructor
  · rintro sub ⟨i,b,_|a⟩
    · exact bit.le.mpr (sub.1 i b)
    exact bit.le.mpr (sub.2 i b a)
  intro code
  exact ⟨fun i b => bit.le.mp (code (i,b,none)),fun i b a => bit.le.mp (code (i,b,some a))⟩

theorem timed.emb (a : Fin m) : Embeds (timed (n := n) (k := k) a) incl := by
  intro x y
  constructor
  · rintro sub ⟨i,b,c⟩
    exact level.le (fun h => ⟨sub.1 i b h.1,h.2⟩) (sub.2 i b c)
  intro code
  refine ⟨?_,fun i b o => level.top (code (i,b,o))⟩
  intro i b h
  have up := level.pass (code (i,b,a)) (fun v => ⟨y.includes v,rfl⟩)
  exact (up ⟨h,rfl⟩).1

theorem decoded2 (two : 2 ≤ k) : Cost n k m 2 r false ↔ n*k*(m+1) ≤ r := by
  constructor
  · rintro ⟨J,c,cap,bound,ok,_⟩
    obtain ⟨e,levels,emb⟩ := (cost reduced J 2).mp ⟨c,bound,ok⟩
    exact emb.binary two levels cap
  intro size
  refine ⟨_,raw,fit (keys _ _ _) size,?_,reduced.sufficient raw.emb,by simp⟩
  intro x u
  unfold raw bit
  split <;> decide

theorem decoded (two : 2 ≤ k) (yes : 0 < m) (levels : 3 ≤ t) :
    Cost n k m t r false ↔ n*k*m ≤ r := by
  constructor
  · rintro ⟨J,c,cap,bound,ok,_⟩
    obtain ⟨e,_,emb⟩ := (cost reduced J t).mp ⟨c,bound,ok⟩
    exact emb.chains two cap
  intro size
  refine ⟨_,timed ⟨0,yes⟩,fit (points _ _ _) size,?_,
    reduced.sufficient (timed.emb _),by simp⟩
  exact fun _ _ => Nat.lt_of_lt_of_le (level.bound _ _) levels

end Pinwheel.Collective.Pooling
