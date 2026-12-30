import Pinwheel.Collective.Greedy
import Pinwheel.Collective.Windows

/-! Timing lemma for two greedy five-clock pulse trains. A release
begins four ticks after each hit and lasts three clocks. The last
release stays on. Each use of a link may independently read the
driver at t or t-1. -/
namespace Pinwheel.Collective.Filter.Relative

open Greedy

abbrev Times := Nat → Nat

def Link (p q : Word) := ∀ t, q t = p t ∨ q t = p (t-1)

structure Drain (s : Word) (T n : Nat) (h : Times) : Prop where
  first : First s T (h 0)
  more : ∀ i, i < n → First s (h i+5) (h (i+1))

structure Releases (p : Word) (T n : Nat) (h : Times) : Prop where
  before : ∀ t, T ≤ t+1 → t < h 0+4 → p t = false
  high : ∀ i, i ≤ n → ∀ t, h i+4 ≤ t → t < h i+7 → p t
  low : ∀ i, i < n → ∀ t, h i+7 ≤ t → t < h (i+1)+4 → p t = false
  done : ∀ t, h n+4 ≤ t → p t

def Gate (D p : Word) : Word := fun t => D t && p t
def Gap (x y : Nat) := x+4 ≤ y ∧ y ≤ x+5

variable {T n m i j t : Nat} {p q s D : Word} {f g : Times}

theorem Drain.start (d : Drain s T n f) (le : i ≤ n) : T ≤ f i := by
  induction i
  · exact d.first.eligible
  rename_i i ih
  have earlier := ih (by omega)
  have next := (d.more i le).eligible
  omega

theorem Drain.direct (d : Drain D T n f) (light : ∀ t, T < t → D t) :
    T + 5*n ≤ f n ∧ f n ≤ T + 5*n+1 := by
  have arrive (i : Nat) (bound : i ≤ n) : T + 5*i ≤ f i ∧ f i ≤ T + 5*i+1 := by
    induction i
    · have a := d.first.eligible
      have b := d.first.earliest (T+1) (by omega) (light _ (by omega))
      omega
    rename_i i ih
    have prev := ih (by omega)
    have lo := (d.more i bound).eligible
    have hi := (d.more i bound).earliest _ (Nat.le_refl _) (light _ (by omega))
    omega
  exact arrive _ (Nat.le_refl _)

theorem Releases.seen (r : Releases p T n f) (wire : Link p q) (le : i ≤ n) :
    q (f i+5) := by
  rcases wire (f i+5) with a | a <;> rw [a] <;> exact r.high _ le _ (by omega) (by omega)

theorem Releases.head (a : Drain s T n f) (r : Releases p T n f)
    (b : Drain (Gate D q) T m g) (wire : Link p q)
    (light : ∀ t, T < t → D t) : Gap (f 0) (g 0) := by
  have start := a.first.eligible
  have begin := b.first.eligible
  have yes := (Bool.and_eq_true _ _).mp b.first.active
  constructor
  · apply Classical.byContradiction
    intro no
    rcases wire (g 0) with x | x <;> rw [x, r.before _ (by omega) (by omega)] at yes <;> exact Bool.false_ne_true yes.2
  apply b.first.earliest _ (by omega)
  exact (Bool.and_eq_true _ _).mpr ⟨light _ (by omega), r.seen wire (Nat.zero_le _)⟩

theorem Releases.step (a : Drain s T n f) (r : Releases p T n f)
    (b : Drain (Gate D q) T m g) (wire : Link p q)
    (light : ∀ t, T < t → D t) (lo : i < n) (hi : i < m)
    (prior : Gap (f i) (g i)) : Gap (f (i+1)) (g (i+1)) := by
  have start : T ≤ f (i+1) := a.start lo
  have next := (a.more i lo).eligible
  have begin := (b.more i hi).eligible
  have yes := (Bool.and_eq_true _ _).mp (b.more i hi).active
  unfold Gap at prior
  constructor
  · apply Classical.byContradiction
    intro no
    rcases wire (g (i+1)) with x | x <;> rw [x, r.low _ lo _ (by omega) (by omega)] at yes <;> exact Bool.false_ne_true yes.2
  apply (b.more i hi).earliest _ (by omega)
  exact (Bool.and_eq_true _ _).mpr ⟨light _ (by omega), r.seen wire lo⟩

theorem Releases.follow (a : Drain s T n f) (r : Releases p T n f)
    (b : Drain (Gate D q) T m g) (wire : Link p q)
    (light : ∀ t, T < t → D t) (le : i ≤ n) (room : i ≤ m) :
    Gap (f i) (g i) := by
  induction i
  · exact r.head a b wire light
  rename_i i ih
  exact r.step a b wire light le room (ih (by omega) (by omega))

theorem Releases.extra (a : Drain s T n f) (r : Releases p T n f)
    (b : Drain (Gate D q) T m g) (wire : Link p q)
    (light : ∀ t, T < t → D t) (enough : n ≤ m) (le : n ≤ i) (bound : i ≤ m) :
    g i = g n + 5*(i-n) := by
  have last := r.follow a b wire light (Nat.le_refl n) enough
  unfold Gap at last
  have start := a.start (Nat.le_refl n)
  induction le
  · simp
  rename_i i le ih
  have eq := ih (by omega)
  have lit : q (g i+5) := by
    rcases wire (g i+5) with y | y <;> rw [y] <;> apply r.done <;> omega
  have both : Gate D q (g i+5) := (Bool.and_eq_true _ _).mpr ⟨light _ (by omega), lit⟩
  have hi := (b.more i bound).earliest _ (Nat.le_refl _) both
  have lo := (b.more i bound).eligible
  change g (i+1) = g n + 5*(i+1-n)
  change g i+5 ≤ g (i+1) at lo
  change n ≤ i at le
  omega

theorem Releases.measure (a : Drain s T n f) (r : Releases p T n f)
    (b : Drain (Gate D q) T m g) (wire : Link p q)
    (light : ∀ t, T < t → D t) (enough : n ≤ m) :
    (g m+4 - (f n+4) - 4)/5 = m-n ∧
    4 + 5*(m-n) ≤ (g m+4) - (f n+4) ∧ (g m+4) - (f n+4) ≤ 5 + 5*(m-n) := by
  have last := r.follow a b wire light (Nat.le_refl n) enough
  have eq := r.extra a b wire light enough enough (Nat.le_refl m)
  unfold Gap at last
  omega

end Pinwheel.Collective.Filter.Relative
