import Std

/-! Iterate any order-reversing Boolean network from the empty state.
Each coordinate can leave its initial alternation at most once. -/
namespace Pinwheel.Collective.Remoteness

variable {V : Type} {t i j k n m : Nat} {v w : V}

abbrev Bits (V : Type) := V → Bool

def Le (x y : Bits V) := ∀ v, x v → y v

def Reverses (F : Bits V → Bits V) := ∀ x y, Le x y → Le (F y) (F x)

def run (F : Bits V → Bits V) : Nat → Bits V
  | 0 => fun _ => false
  | t+1 => F (run F t)

def Changes (F : Bits V → Bits V) (v : V) (t : Nat) := run F t v ≠ run F (t+2) v

def Hits (F : Bits V → Bits V) (v : V) : Nat → Nat
  | 0 => 0
  | n+1 => Hits F v n + (run F (n+1) v).toNat

variable {F : Bits V → Bits V}

theorem Reverses.nested (anti : Reverses F) (t : Nat) :
    (Le (run F t) (run F (t+2)) ∧ Le (run F (t+2)) (run F (t+1))) ∨
    (Le (run F (t+1)) (run F (t+2)) ∧ Le (run F (t+2)) (run F t)) := by
  induction t
  · exact Or.inl ⟨fun _ z => by contradiction, anti _ _ (fun _ z => by contradiction)⟩
  rename_i t ih; rcases ih with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inr ⟨anti _ _ b, anti _ _ a⟩
  exact Or.inl ⟨anti _ _ b, anti _ _ a⟩

theorem Reverses.fixed (anti : Reverses F) (eq : run F t v = run F (t+1) v) :
    run F (t+1) v = run F (t+2) v := by
  rcases anti.nested t with ⟨a,b⟩|⟨a,b⟩
  · exact Bool.eq_iff_iff.mpr ⟨fun z => a v (eq.trans z), b v⟩
  exact Bool.eq_iff_iff.mpr ⟨a v, fun z => eq.symm.trans (b v z)⟩

theorem Reverses.after (anti : Reverses F) (eq : run F t v = run F (t+1) v) (lo : t ≤ i) :
    run F i v = run F t v := by
  induction lo
  · rfl
  rename_i i le ih
  have prior : run F i v = run F (i+1) v := by
    clear ih; induction le; exact eq; exact anti.fixed ‹_›
  exact prior.symm.trans ih

theorem Changes.ends (c : Changes F v t) (anti : Reverses F) :
    run F (t+1) v = run F (t+2) v := by
  by_cases eq : run F t v = run F (t+1) v
  · exact anti.fixed eq
  unfold Changes at c
  cases a : run F t v <;> cases b : run F (t+1) v <;> cases d : run F (t+2) v <;> simp_all

theorem Changes.before (c : Changes F v t) (anti : Reverses F) (le : i ≤ t) :
    run F i v ≠ run F (i+1) v := by
  intro eq; exact c ((anti.after eq le).trans (anti.after eq (i := t+2) (by omega)).symm)

theorem Changes.latest (c : Changes F v t) (anti : Reverses F) (later : Changes F v i) :
    i ≤ t := by
  apply Nat.le_of_not_gt; intro lt; exact later.before anti lt (c.ends anti)

theorem Changes.unique (c : Changes F v t) (anti : Reverses F) (other : Changes F v i) :
    t = i := by
  exact Nat.le_antisymm (other.latest anti c) (c.latest anti other)

theorem Changes.alternates (c : Changes F v t) (anti : Reverses F) (le : i ≤ t+1) :
    run F i v = decide (i%2 = 1) := by
  induction i
  · rfl
  rename_i i ih
  have ne := c.before anti (i := i) (by omega)
  rw [ih (by omega)] at ne
  cases a : run F (i+1) v <;> rw [a] at ne <;> simp_all <;> omega

theorem Changes.final (c : Changes F v t) (anti : Reverses F) (le : t+1 ≤ i) :
    run F i v = decide (t%2 = 0) := by
  rw [anti.after (c.ends anti) le, c.alternates anti (Nat.le_refl _)]
  simp; omega

theorem Changes.prior (c : Changes F v (t+1)) : ∃ w, Changes F w t := by
  apply Classical.byContradiction
  intro none
  have eq : run F t = run F (t+2) := by
    funext w; apply Classical.byContradiction; intro neq; exact none ⟨w,neq⟩
  exact c (congrFun (congrArg F eq) v)

theorem Changes.support (c : Changes F v t) (anti : Reverses F) :
    ∃ xs : List V, xs.Nodup ∧ xs.length = t+1 ∧ ∀ w ∈ xs, ∃ s, s ≤ t ∧ Changes F w s := by
  induction t generalizing v
  · exact ⟨[v], by simp, rfl, by intro w mem; rw [List.mem_singleton.mp mem]; exact ⟨_,Nat.le_refl _,c⟩⟩
  rename_i t ih
  obtain ⟨w,past⟩ := c.prior
  obtain ⟨xs, distinct, len, hits⟩ := ih past
  have fresh : v ∉ xs := by
    intro mem; obtain ⟨s, le, found⟩ := hits _ mem; have := found.unique anti c; omega
  refine ⟨v::xs, List.nodup_cons.mpr ⟨fresh,distinct⟩, by rw [List.length_cons,len], ?_⟩
  intro u mem; rcases List.mem_cons.mp mem with rfl|old
  · exact ⟨_,Nat.le_refl _,c⟩
  obtain ⟨s,le,old⟩ := hits u old; exact ⟨s,by omega,old⟩

theorem Changes.bound {f : Bits (Fin m) → Bits (Fin m)} {a : Fin m}
    (c : Changes f a t) (anti : Reverses f) : t < m := by
  obtain ⟨xs,distinct,len,_⟩ := c.support anti
  have le := distinct.length_le_of_subset (l₂ := List.finRange m) (fun u _ => List.mem_finRange u)
  rwa [len,List.length_finRange] at le

end Pinwheel.Collective.Remoteness
