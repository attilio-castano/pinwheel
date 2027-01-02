import Pinwheel.Collective.AdmitCost

/-! No tree assumption. A pair's loss date is independent of the two payloads. -/
namespace Pinwheel.Collective.Alphabet

variable {i j l m u w x y p q v : Nat} {r : Nat → Nat}

structure Mask where
  offer : Nat → Nat → Bool
  drop : Nat → Nat → Bool

variable {t : Mask} {xs : List Mask}

/-- Row i may encode any natural x. Out-of-range inputs can always be
treated as copies of an in-range input. -/
def Hit (t : Mask) (i j x y : Nat) := t.drop i x = true ∧ t.offer j y = true

def Always (t : Mask) (i j : Nat) := ∀ x y, Hit t i j x y

def Wait (t : Mask) (i j : Nat) :=
  ∀ x y, ¬ Hit t i j x y ∧ ¬ Hit t j i y x

/-- For this pair there is a fixed separating slot with no earlier deletion. -/
def Duel (i j : Nat) : List Mask → Prop
  | [] => False
  | t :: xs => Always t i j ∨ (Wait t i j ∧ Duel i j xs)

def Member (l u i : Nat) := l ≤ i ∧ i < u

structure Stable (xs : List Mask) (l u : Nat) : Prop where
  alone : ∀ t ∈ xs, ∀ i, Member l u i → ∀ x, ¬ Hit t i i x x
  order : ∀ i j, l ≤ i → i < j → j < u → Duel i j xs

def Fixed (t : Mask) (i : Nat) := ∀ x y, t.offer i x = t.offer i y

def Decides (t : Mask) (l u : Nat) :=
  ∃ i j, l ≤ i ∧ i < j ∧ j < u ∧ Always t i j

theorem Stable.forward (h : Stable (t::xs) l u) (a : Member l u i) (b : Member l u j)
    (e : i < j) (z : Hit t i j x y) : Always t i j := by
  rcases h.order i j a.1 e b.2 with w|⟨wait,_⟩
  · exact w
  · exact False.elim ((wait x y).1 z)

theorem Stable.only (h : Stable (t::xs) l u) (a : Member l u i) (b : Member l u j)
    (z : Hit t i j x y) (same : i = j → x = y) : i < j := by
  rcases Nat.lt_trichotomy i j with e|e|e
  · exact e
  · specialize same e
    subst j; subst y
    exact False.elim (h.alone t (by simp) i a x z)
  · rcases h.order j i b.1 e a.2 with w|⟨wait,_⟩
    · exact False.elim (h.alone t (by simp) i a x ⟨z.1,(w y x).2⟩)
    · exact False.elim ((wait y x).2 z)

theorem Stable.rigid (h : Stable (t::xs) l u) (d : Decides t l u)
    (b : Member l u j) : Fixed t j := by
  obtain ⟨p,q,a,c,e,f⟩ := d
  have hp : Member l u p := ⟨a,by omega⟩
  have force : ∀ x, t.offer j x = true → ∀ y, t.offer j y = true := by
    intro x yes y
    have hit : Hit t p j x x := ⟨(f x x).1,yes⟩
    have lt := h.only hp b hit (fun _ => rfl)
    exact (h.forward hp b lt hit x y).2
  intro x y
  exact Bool.eq_iff_iff.mpr ⟨fun z => force x z y,fun z => force y z x⟩

theorem Stable.tail (h : Stable (t::xs) l u) (left : l ≤ p) (right : q ≤ u)
    (off : ¬ Decides t p q) : Stable xs p q := by
  constructor
  · intro c mc i hi x
    exact h.alone c (List.mem_cons_of_mem _ mc) i ⟨Nat.le_trans left hi.1,Nat.lt_of_lt_of_le hi.2 right⟩ x
  · intro i j a b d
    rcases h.order i j (Nat.le_trans left a) b (Nat.lt_of_lt_of_le d right) with yes|⟨_,e⟩
    · exact False.elim (off ⟨i,j,a,b,d,yes⟩)
    · exact e

theorem first {P : Nat → Prop} (h : P q) : ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  induction q using Nat.strongRecOn
  rename_i q ih
  by_cases z : ∃ j, j < q ∧ P j
  · obtain ⟨j,e,hj⟩ := z
    exact ih j e hj
  · exact ⟨q,h,fun j hj => Nat.le_of_not_lt (fun lt => z ⟨j,lt,hj⟩)⟩

theorem Stable.split (h : Stable (t::xs) l u) (d : Decides t l u) :
    ∃ m, l < m ∧ m < u ∧ Stable xs l m ∧ Stable xs m u := by
  obtain ⟨p,q,a,c,e,f⟩ := d
  let P := fun j => Member l u j ∧ t.offer j 0 = true
  obtain ⟨m,⟨hm,one⟩,small⟩ := first (P:=P) (q:=q) ⟨⟨by omega,e⟩,(f 0 0).2⟩
  have hit : Hit t p m 0 0 := ⟨(f 0 0).1,one⟩
  have lt := h.only ⟨a,by omega⟩ hm hit (fun _ => rfl)
  refine ⟨m,by omega,hm.2,h.tail (Nat.le_refl _) (Nat.le_of_lt hm.2) ?_,
    h.tail hm.1 (Nat.le_refl _) ?_⟩
  · rintro ⟨i,j,lo,ij,hi,y⟩
    exact Nat.not_le_of_lt hi (small j ⟨⟨by omega,Nat.lt_trans hi hm.2⟩,(y 0 0).2⟩)
  · rintro ⟨i,j,lo,ij,hi,y⟩
    have z : Hit t i m 0 0 := ⟨(y 0 0).1,one⟩
    have a' := h.only ⟨Nat.le_trans hm.1 lo,by omega⟩ hm z (fun _ => rfl)
    omega

end Pinwheel.Collective.Alphabet
