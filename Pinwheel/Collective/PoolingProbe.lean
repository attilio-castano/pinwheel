import Pinwheel.Collective.PoolingBudget

/-! For each demand let the test table choose the same resource
on and after the given row. Choose a different resource before it.
Two distinct tests cannot each contain the other's demand. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

variable {u v : Key n k m}

def deny (u : Key n k m) : Plan n k m :=
  tidy (fun i b => (i,b,none) ≠ u) (fun i b a => (i,b,some a) ≠ u)

def twist (b : Fin k) (two : 2 ≤ k) : Fin k :=
  if b.val = 0 then ⟨1,two⟩ else ⟨0,by omega⟩

def route (i : Fin n) (b : Fin k) (two : 2 ≤ k) (j : Fin n) :=
  if i.val ≤ j.val then b else twist b two

def atom (path : Fin n → Fin k) (m : Nat) : Plan n k m :=
  tidy (fun i b => path i = b) (fun _ _ _ => False)

def probe (two : 2 ≤ k) : Key n k m → Plan n k m
  | (i,b,none) => atom (route i b two) m
  | (i,b,some a) => tidy (fun _ _ => True)
      (fun j c o => (i,b,a) = (j,c,o))

theorem excluded : incl x (deny u) ↔ ¬has x u := by
  rw [deny,tidy.bound]
  constructor
  · rintro ⟨d,g⟩
    rcases u with ⟨i,b,_|a⟩
    · exact fun on => d i b on rfl
    exact fun on => g i b a on rfl
  intro no
  constructor
  · rintro i b yes rfl; exact no yes
  rintro i b a yes rfl
  exact no yes

theorem twist.diff (b : Fin k) (two : 2 ≤ k) : twist b two ≠ b := by
  unfold twist
  split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega

theorem atom.ask (p : Fin n → Fin k) : (atom p m).ask i b ↔ p i = b := by
  exact ⟨And.right,fun eq => ⟨fun _ => ⟨_,rfl⟩,eq⟩⟩

theorem atom.off (p : Fin n → Fin k) : ¬(atom p m).grant i b a := by
  exact fun on => on.2.2

theorem engaged (two : 2 ≤ k) (u : Key n k m) : has (probe two u) u := by
  rcases u with ⟨i,b,_|a⟩
  · exact (atom.ask (route i b two) (m := m) (i := i)).mpr (if_pos (Nat.le_refl _))
  exact ⟨fun _ => ⟨b,trivial⟩,trivial,rfl⟩

theorem grant.eq (two : 2 ≤ k) (s t : Point n k m) :
    has (probe two (s.1,s.2.1,some s.2.2)) (t.1,t.2.1,some t.2.2) → s = t := by
  exact fun on => on.2.2

theorem probe.unique (two : 2 ≤ k) (l : has (probe two u) v) (r : has (probe two v) u) : u = v := by
  rcases u with ⟨i,b,_|a⟩ <;> rcases v with ⟨j,c,_|o⟩
  · have left : route i b two j = c := (atom.ask (route i b two) (m := m)).mp l
    have right : route j c two i = b := (atom.ask (route j c two) (m := m)).mp r
    unfold route at left right
    split at left <;> split at right <;> have := twist.diff b two <;> have := twist.diff c two <;> grind
  · exact False.elim (atom.off (route i b two) l)
  · exact False.elim (atom.off (route j c two) r)
  have eq : (i,b,a) = (j,c,o) := l.2.2
  cases eq; rfl

end Pinwheel.Collective.Pooling
