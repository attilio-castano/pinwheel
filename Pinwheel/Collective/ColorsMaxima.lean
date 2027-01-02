import Pinwheel.Collective.ColorsLevels

/-! There are at most three maximal losing sets. A request shared by
two such sets is invisible in the block and belongs to every one. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}

structure ThreeLosses (F : SetOf n → Bool) (i j l : SetOf n) : Prop where
  a : Maximal F i
  b : Maximal F j
  c : Maximal F l
  ab : i ≠ j
  bc : j ≠ l
  ac : i ≠ l

theorem separateLosses (inc : Increasing F) (a : Maximal F i)
    (b : sub x i) (c : sub y j) (win : F (unite x y) = true) : i ≠ j := by
  rintro rfl
  have h : sub (unite x y) i := by
    intro p hp
    simp only [unite,Bool.or_eq_true] at hp
    exact hp.elim (b p) (c p)
  exact Bool.noConfusion (a.1.symm.trans (inc _ _ h win))

theorem threeLosses (inc : Increasing F) (t : Triangle F) :
    ∃ i j l, ThreeLosses F i j l := by
  obtain ⟨x,y,z,a,b,c,xy,xz,yz⟩ := t
  obtain ⟨i,xi,ai⟩ := Five.maximal a
  obtain ⟨j,yj,bj⟩ := Five.maximal b
  obtain ⟨l,zl,cl⟩ := Five.maximal c
  exact ⟨i,j,l,ai,bj,cl,separateLosses inc ai xi yj xy,separateLosses inc bj yj zl yz,
    separateLosses inc ai xi zl xz⟩

theorem Separates.colors (hk : 3 ≤ k) (h : Separates k F w)
    (a : Maximal F x) (b : Maximal F y) (ne : x ≠ y) :
    delay (read w x) % 3 ≠ delay (read w y) % 3 := by
  exact different hk (h.cheap a.1) (h.cheap b.1)
    (h.rich hk (Five.incompatible a b ne))

theorem threeOnly (a b c d : Nat) (ab : a%3 ≠ b%3) (bc : b%3 ≠ c%3)
    (ac : a%3 ≠ c%3) (da : d%3 ≠ a%3) (db : d%3 ≠ b%3) (dc : d%3 ≠ c%3) : False := by
  omega

theorem ThreeLosses.all (hk : 3 ≤ k) (h : Separates k F w)
    (t : ThreeLosses F i j l) (a : Maximal F s) : s = i ∨ s = j ∨ s = l := by
  by_cases si : s = i
  · exact Or.inl si
  by_cases sj : s = j
  · exact Or.inr (Or.inl sj)
  by_cases sl : s = l
  · exact Or.inr (Or.inr sl)
  exact (threeOnly _ _ _ _ (h.colors hk t.a t.b t.ab) (h.colors hk t.b t.c t.bc)
    (h.colors hk t.a t.c t.ac) (h.colors hk a t.a si) (h.colors hk a t.b sj)
    (h.colors hk a t.c sl)).elim

theorem Separates.overlap (hk : 3 ≤ k) (inc : Increasing F) (h : Separates k F w)
    (a : Maximal F i) (b : Maximal F j) (c : Maximal F l) (ne : i ≠ j)
    (p : sub s i) (q : sub s j) : sub s l := by
  have no := shared hk (h.cheap a.1) (h.cheap b.1)
    (h.rich hk (Five.incompatible a b ne)) (h.cheap (Five.below inc p a.1)) p q
  have lose : F (unite s l) = false := by
    apply Bool.eq_false_iff.mpr
    intro win
    exact no (visible (h.cheap c.1) (h.rich hk win))
  have eq := c.2 _ (Five.right s l) lose
  exact (show sub s (unite s l) from Five.left _ _) |>.trans (by rw [← eq]; exact fun _ a => a)

theorem disjoint (hk : 3 ≤ k) (inc : Increasing F) (h : Separates k F w)
    (a : Maximal F i) (b : Maximal F j) (c : Maximal F l) (ne : j ≠ l) :
    sub x i ↔ sub x (unite i j) ∧ sub x (unite i l) := by
  constructor
  · exact fun p => ⟨p.trans (Five.left _ _),p.trans (Five.left _ _)⟩
  rintro ⟨p,q⟩
  let s : SetOf n := fun t => j t && l t
  have under : sub s i := h.overlap hk inc b c a ne
    (fun t r => (Bool.and_eq_true _ _ |>.mp r).1) (fun t r => (Bool.and_eq_true _ _ |>.mp r).2)
  intro t r
  have u := p t r
  have v := q t r
  have z := under t
  simp only [unite,s] at u v z
  grind

end Pinwheel.Collective.Colors
