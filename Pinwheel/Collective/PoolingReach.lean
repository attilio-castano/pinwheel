import Pinwheel.Collective.PoolingSignals

/-! The raw code attains the lower bound, even pooling
all possible populations. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

variable {p : Plan n k m → Prop}

noncomputable def resolve (p : Plan n k m → Prop) :=
  pack (fun i b => ∀ x, p x → x.ask i b) (fun i b a => ∀ x, p x → x.grant i b a)

def flag (s : Sheet n k m) : Key n k m → Prop
  | (i,b,none) => need s i b
  | (i,b,some a) => allow s i b a

theorem resolve.flags (u : Key n k m) : flag (resolve p) u ↔ ∀ x, p x → has x u := by
  rcases u with ⟨i,b,_|a⟩
  · simp [flag,need,resolve,pack,has]
  simp only [flag,allow,resolve,pack,has]
  split
  · rfl
  rename_i no
  exact ⟨fun h => False.elim h,fun all => False.elim (no (fun x hit => x.includes (all x hit)))⟩

theorem resolve.read (nonempty : ∃ x, p x) (u : Key n k m) (t : Nat) :
    t ≤ bit (flag (resolve p) u) ↔ Read raw p u t := by
  rw [resolve.flags]
  constructor
  · exact fun yes x on => Nat.le_trans yes (bit.le.mpr (fun all => all x on))
  intro all
  unfold bit
  split
  · rename_i yes
    obtain ⟨x,on⟩ := nonempty
    simpa [raw,bit,yes x on] using all x on
  rename_i off
  obtain ⟨x,fail⟩ := not_forall.mp off
  obtain ⟨hit,no⟩ := Classical.not_imp.mp fail
  simpa [raw,bit,no] using all x hit

theorem raw.bound : Few (reachable (raw (n := n) (k := k) (m := m))) ((2^m+1)^(n*k)) := by
  apply Pairs.cover (sheets n k m) (fun s u t => t ≤ bit (flag s u))
  rintro _ ⟨p,nonempty,rfl⟩
  exact ⟨resolve p,funext fun u => funext fun t => propext (resolve.read nonempty u t)⟩

theorem livePair.reachable {s : Signal I} (h : livePair e s) : Pooling.reachable e s := by
  obtain ⟨x,y,_,_,rfl⟩ := h
  exact ⟨_,⟨x,Or.inl rfl⟩,rfl⟩

theorem disclosure (three : 3 ≤ k) :
    (∃ (J : Type) (code : Plan n k m → J → Nat),
      Few (fun _ : J => True) (n*k*(m+1)) ∧ Levels code 2 ∧
      Enough code incl accepts ∧ Few (reachable code) r) ↔
    (2^m+1)^(n*k) ≤ r := by
  constructor
  · rintro ⟨J,code,size,cap,ok,few⟩
    exact Pairs.capacity (Pairs.implies (observations three size cap ok)
      (fun _ h => h.reachable)) few
  intro le
  refine ⟨_,raw,fit (keys _ _ _) (Nat.le_refl _),?_,reduced.sufficient raw.emb,?_⟩
  · intro x u; unfold raw bit; split <;> decide
  obtain ⟨l,len,all⟩ := raw.bound (n := n) (k := k) (m := m)
  exact ⟨l,Nat.le_trans len le,all⟩

end Pinwheel.Collective.Pooling
