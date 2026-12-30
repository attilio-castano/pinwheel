import Pinwheel.Collective.PlanarExistence

/-! Boundary placements, masks and words on the integer cover. -/
namespace Pinwheel.Collective.Planar

open Synthesis

abbrev Mask := Nat → Int → Bool → Prop
abbrev Word := Nat → Int → Bool

structure Profile (L : Layout) (f : Map) : Prop where
  cell : ∀ i, 0 ≤ i → i < L.h → Cell L i (f i)
  fifo : ∀ i j, 0 ≤ i → i ≤ j → j < L.h → f i ≤ f j

def capShift (L : Layout) (d i : Int) := min (i+d) (L.H i)

def Total (L : Layout) (M : Mask) :=
  ∀ t, t < L.n → ∀ x, ∃ b, M t (x%L.k) b

def Legal (L : Layout) (M : Mask) (w : Word) :=
  ∀ t, t < L.n → ∀ x, M t (x%L.k) (w t (x%L.k))

def pulse (k : Int) (w : Word) (t : Nat) (x : Int) :=
  if w t (x%k) then x+1 else x

def moves (k : Int) (w : Word) (n : Nat) := (List.range n).map (pulse k w)

def play (k : Int) (w : Word) (x : Int) (t : Nat) :=
  run (moves k w t) x

def Realizes (L : Layout) (w : Word) (f : Map) :=
  ∀ i, 0 ≤ i → i < L.h → play L.k w (L.P i) L.n = L.Q (f i)

def Feasible (L : Layout) (M : Mask) :=
  ∀ f, Profile L f → ∃ w, Legal L M w ∧ Realizes L w f

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}
variable {L : Layout} {M : Mask} {w : Word} {f : Map} {k : Int}

theorem Layout.neutral (L : Layout) : Profile L id := by
  constructor
  · intro i lo hi; exact ⟨lo,hi,Int.le_refl _,(L.cap.delay _ lo hi).1⟩
  exact fun _ _ _ le _ => le

theorem Layout.limit (L : Layout) : Profile L L.H := by
  exact ⟨fun _ lo hi => ⟨lo,hi,(L.cap.delay _ lo hi).1,Int.le_refl _⟩,L.cap.fifo⟩

theorem Layout.shift (L : Layout) {d} (pos : 0 ≤ d) : Profile L (capShift L d) := by
  constructor
  · intro i lo hi; have := L.cap.delay i lo hi; unfold capShift; exact ⟨lo,hi,by omega,by omega⟩
  intro i j lo le hi; have := L.cap.fifo _ _ lo le hi; unfold capShift; omega

theorem Cell.shifted (c : Cell L i j) {d} (disp : j-i = d) : capShift L d i = j := by
  unfold capShift; have := c.reach; omega

theorem Legal.total (a : Legal L M w) : Total L M := by
  exact fun t time x => ⟨_,a t time x⟩

theorem pulse.move (k w t x) : x ≤ pulse k w t x ∧ pulse k w t x ≤ x+1 := by
  unfold pulse; split <;> omega

theorem pulse.mono (k w t) : Sorted (pulse k w t) := by
  intro x y le
  by_cases eq : x = y
  · subst y; exact Int.le_refl _
  have := move k w t x; have := move k w t y; omega

theorem pulse.turn (k w t) : Period k k (pulse k w t) := by
  intro x; unfold pulse; rw [Int.add_emod_right]; split <;> omega

theorem play.start (k w x) : play k w x 0 = x := by
  rfl

theorem play.next (k w x t) : play k w x (t+1) = pulse k w t (play k w x t) := by
  unfold play moves run; rw [List.range_succ,List.map_append,List.foldl_append]; rfl

theorem play.follows (start : p 0 = x)
    (step : ∀ s, s < t → p (s+1) = pulse k w s (p s)) : play k w x t = p t := by
  induction t
  · exact start.symm
  rename_i t ih
  rw [next,step _ (by omega),ih (fun s h => step s (by omega))]

theorem play.turn (k w t x) : play k w (x+k) t = play k w x t+k := by
  induction t
  · rfl
  rename_i t ih; rw [next,next,ih,pulse.turn]

theorem play.ordered (lt : play k w x z < play k w y z) (time : t ≤ z) :
    play k w x t < play k w y t := by
  induction z
  · have : t = 0 := by omega
    exact this.symm ▸ lt
  rename_i u ih
  by_cases stop : t = u+1
  · rw [stop]; exact lt
  apply ih _ (by omega)
  apply Int.lt_of_not_ge; intro ge
  rw [next,next] at lt; have := pulse.mono k w u _ _ ge; omega

theorem Realizes.order (a : Realizes L w f) (lo : 0 ≤ i) (hi : i < L.h)
    (left : 0 ≤ j) (right : j < L.h) (lt : f i < f j) (time : t ≤ L.n) :
    play L.k w (L.P i) t < play L.k w (L.P j) t := by
  apply play.ordered _ time
  rw [a _ lo hi,a _ left right]
  have := L.dst.gap (Int.le_of_lt lt); omega

theorem Realizes.seam (a : Realizes L w id) (time : t ≤ L.n) :
    play L.k w (L.P (L.h-1)) t < play L.k w (L.P 0) t + L.k := by
  have := L.src.labels
  rw [← play.turn]; apply play.ordered _ time
  rw [play.turn,a _ (by omega) (by omega),a _ (by omega) (by omega)]
  have q := L.dst.step (L.h-1)
  have eq := L.dst.turn 0
  simp only [id_eq] at *; rw [show L.h-1+1 = 0+L.h by omega,eq] at q; exact q

end Pinwheel.Collective.Planar
