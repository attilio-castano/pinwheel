import Pinwheel.Collective.AlignmentWords
import Pinwheel.Collective.GuardFlight

/-! A signal contract for composing guarded rows. Tick t denotes the raw sample. -/
namespace Pinwheel.Collective.Alignment

open Cycle

variable {B : Grid} {m n i j t k s : Nat} {b d a : Bool}

structure Worker where
  profile : Profile
  init : Bool → Nat
  data : Bool → Row
  above : Bool → Row
  high : Bool
  span : Nat

def Worker.q (w : Worker) (b d a : Bool) : Nat → Nat
  | 0 => w.init a
  | t+1 => tick w.profile.stride (w.q b d a t) (w.data b t && w.above d t)

def Worker.listen (w : Worker) (b d a : Bool) (t : Nat) :=
  w.q b d a t = 0 ∧ w.data b t = true

def Worker.send (w : Worker) (b d a : Bool) (t : Nat) :=
  w.profile.releases (w.q b d a t)

structure Implements (w : Worker) : Prop where
  states : Function.Injective w.init
  small : ∀ a, w.init a < w.profile.stride
  final : ∀ b d a, w.q b d a w.span = w.init (right b d a)

def Reads (w : Worker) (t : Nat) (level : Bool) :=
  ∀ b d a, w.send b d a t = (down b d a == level)

variable {w : Worker} {level : Bool}

theorem Implements.smallAt (h : Implements w) (b d a t) :
    w.q b d a t < w.profile.stride := by
  induction t
  · exact h.small a
  rename_i t ih; rw [Worker.q]; unfold tick; split <;> omega

theorem Implements.persist (n : Nat) (t : Nat)
    (same : ∀ s, t ≤ s → s < n → w.above d s = w.above a s)
    {x y} (eq : w.q b d x t = w.q b a y t) (time : t ≤ n) :
    w.q b d x n = w.q b a y n := by
  induction time
  · exact eq
  rename_i u after ih; rw [Worker.q,Worker.q,same u after (by omega),ih (fun s l r => same s l (by omega))]

theorem Implements.recover (h : Implements w) (t : Nat)
    (same : ∀ s, t ≤ s → s < w.span → w.above false s = w.above true s)
    (time : t ≤ w.span) {a d x y}
    (eq : w.q true d a t = w.q true y x t) : d = y := by
  have agree : ∀ s, t ≤ s → s < w.span → w.above d s = w.above y s := by
    intro s l r; cases d <;> cases y <;> first | rfl | exact same s l r | exact (same s l r).symm
  have := persist _ _ agree eq time
  rw [h.final,h.final] at this
  simpa [right] using h.states this

theorem Implements.capacity (h : Implements w) (tap : Reads w t level)
    (same : ∀ s, t ≤ s → s < w.span → w.above false s = w.above true s)
    (time : t ≤ w.span) :
    Function.Injective (fun p : Bool × Bool => w.q true p.1 p.2 t) := by
  rintro ⟨d,a⟩ ⟨y,x⟩ eq
  change w.q true d a t = w.q true y x t at eq
  have high := tap true d a; have low := tap true y x
  unfold Worker.send at high low; rw [eq,low] at high
  have := h.recover _ same time eq; subst y
  cases a <;> cases x <;> cases level <;> simp [down] at *

def Contrast (w : Worker) (s : Nat) :=
  w.above false s ≠ w.above true s

/-- Choose equal expected levels where one of the two cannot matter. -/
def Trimmed (w : Worker) :=
  ∀ s, s < w.span → Contrast w s → ∀ d, ∃ b a, w.listen b d a s

/-- Every actual use is within the predecessor frame or the
guaranteed prefix of the next. k excludes the two clock delay. -/
structure Fits (v w : Worker) (k : Nat) : Prop where
  size : w.span = v.span
  delay : k ≤ w.span
  feed : ∀ s, s < w.span → ∀ b d a, w.listen b d a s → ∀ x y z,
    (s+k < w.span → down x y z = d) →
      (v.send x y z ((s+k)%w.span) == w.high) = w.above d s

variable {v : Worker}

theorem Implements.different (h : Implements w) :
    ∃ s, s < w.span ∧ Contrast w s := by
  apply Classical.byContradiction; intro same
  have eq (s) (_ : 0 ≤ s) (hi : s < w.span) : w.above false s = w.above true s := by
    apply Classical.byContradiction; intro ne; exact same ⟨s,hi,ne⟩
  have bad := h.recover 0 eq (Nat.zero_le _) (a := false) (x := false) (d := false) (y := true) rfl
  contradiction

private theorem lastBefore {P : Nat → Prop} (n : Nat) (found : ∃ s, s < n ∧ P s) :
    ∃ s, s < n ∧ P s ∧ ∀ u, s < u → u < n → ¬ P u := by
  induction n
  · obtain ⟨_,bad,_⟩ := found; omega
  rename_i n ih
  by_cases yes : P n
  · exact ⟨n,by omega,yes,fun _ _ _ => by omega⟩
  obtain ⟨u,lt,ok⟩ := found
  have ne : u ≠ n := by rintro rfl; exact yes ok
  obtain ⟨s,x,y,z⟩ := ih ⟨u,by omega,ok⟩
  refine ⟨s,by omega,y,?_⟩
  intro i after hi
  by_cases eq : i = n
  · rw [eq]; exact yes
  exact z i after (by omega)

theorem Fits.early (link : Fits v w k) (ok : Trimmed w)
    (small : s < w.span) (diff : Contrast w s) : s+k < w.span := by
  obtain ⟨b,a,l⟩ := ok s small diff false; obtain ⟨x,y,r⟩ := ok s small diff true
  apply Nat.lt_of_not_ge; intro late
  have one := link.feed s small _ _ _ l false false false (by intro; omega)
  have two := link.feed s small _ _ _ r false false false (by intro; omega)
  exact diff (one.symm.trans two)

theorem Fits.tap (link : Fits v w k) (ok : Trimmed w)
    (small : s < w.span) (diff : Contrast w s) :
    Reads v (s+k) (w.above true s == w.high) := by
  intro b d a
  obtain ⟨x,y,l⟩ := ok s small diff (down b d a)
  have yes := link.feed s small _ _ _ l b d a (fun _ => rfl)
  rw [Nat.mod_eq_of_lt (link.early ok small diff)] at yes
  unfold Contrast at diff
  cases e : down b d a <;> rw [e] at yes <;>
    cases h : w.high <;> cases f : w.above false s <;> cases g : w.above true s <;>
    simp_all

theorem Fits.four (h : Implements w) (link : Fits w w k) (ok : Trimmed w)
    (pos : 0 < k) :
    ∃ t level, t < w.span ∧ Reads w t level ∧
      Function.Injective (fun p : Bool × Bool => w.q true p.1 p.2 t) := by
  obtain ⟨s,lt,diff,last⟩ := lastBefore _ h.different
  have early := link.early ok lt diff; have tap := link.tap ok lt diff
  refine ⟨_,_,early,tap,h.capacity tap ?_ (by omega)⟩
  intro i lo hi; apply Classical.byContradiction; intro ne; exact last i (by omega) hi ne

end Pinwheel.Collective.Alignment
