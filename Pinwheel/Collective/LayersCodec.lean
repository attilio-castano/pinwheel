import Std

/-! Constant weight labels, and the order tested by a bank that can only delete. -/
namespace Pinwheel.Collective.Layers

variable {n k r i j : Nat} {b : Bool}

abbrev Word := List Bool
abbrev Family := List Word

def weight (w : Word) := w.count true

def sub : Word → Word → Prop
  | [], [] => True
  | a::x, b::y => (a → b) ∧ sub x y
  | _, _ => False

def chain (x y : Word) := sub x y ∧ weight x < weight y

def Antichain (A : Family) := ∀ x ∈ A, ∀ y ∈ A, sub x y → x = y

def pref (b : Bool) (w : Word) := b::w
def double (A : Family) := A.map (pref false) ++ A.map (pref true)

def cube : Nat → Family
  | 0 => [[]]
  | n+1 => double (cube n)

def middle (n : Nat) (w : Word) := weight w == n/2
def layer (n : Nat) := (cube n).filter (middle n)

variable {x y : Word} {A B : Family}

theorem count (b : Bool) (x : Word) : weight (b::x) = weight x+b.toNat := by
  cases b <;> simp [weight]

theorem refl (x : Word) : sub x x := by
  induction x <;> simp_all [sub]

theorem grow (h : sub x y) : weight x < weight y ∨ x = y := by
  induction x generalizing y
  · cases y
    · exact .inr rfl
    · contradiction
  rename_i a x ih
  cases y
  · contradiction
  rename_i b y
  rw [sub] at h
  have q := ih h.2
  clear ih
  rw [count,count]
  rcases q with q|rfl <;> cases a <;> cases b <;> simp_all <;> omega

theorem same (n : Nat) : Antichain (layer n) := by
  intro x hx y hy h
  simp [layer,middle] at hx hy
  rcases grow h with lt|eq
  · omega
  · exact eq

theorem member : x ∈ cube n ↔ x.length = n := by
  induction n generalizing x
  · simp [cube]
  · rename_i n ih
    cases x
    · simp [cube,double,pref]
    · rename_i b x
      cases b <;> simp [cube,double,pref,ih]

theorem unique (n : Nat) : (cube n).Nodup := by
  induction n
  · simp [cube]
  rename_i n ih
  have left (b : Bool) : ((cube n).map (pref b)).Nodup :=
    List.Pairwise.map _ (by intro _ _ ne p; exact ne (List.cons.inj p).2) ih
  simp only [cube,double,List.nodup_append]
  refine ⟨left _,left _,?_⟩
  simp [pref]

theorem layer_unique (n : Nat) : (layer n).Nodup := by
  exact (unique n).sublist List.filter_sublist

end Pinwheel.Collective.Layers
