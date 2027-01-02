import Pinwheel.Collective.AlignmentClock

/-! Concatenate cells and link rows, allowing a tap to cross into the next frame. -/
namespace Pinwheel.Collective.Alignment

open Cycle

variable {B : Grid} {m n i j t k s : Nat} {b d a : Bool}
variable {w v : Worker} {level : Bool}

/-- Input in the second pin's physical polarity. -/
abbrev Signal := Nat → Row
abbrev History := Nat → Nat → Nat

structure Run (w : Worker) (bits : Row) (input : Signal) (ph : History) : Prop where
  start : ph 0 0 = w.init true
  step : ∀ j t, t < w.span → ph j (t+1) =
    tick w.profile.stride (ph j t) (w.data (bits j) t && (input j t == w.high))
  join : ∀ j, ph (j+1) 0 = ph j w.span

def Agrees (w : Worker) (bits upper : Row) (ph : History) :=
  ∀ j t, t ≤ w.span → ph j t = w.q (bits j) (upper j) (state bits upper j) t

def Correct (w : Worker) (bits upper : Row) (input : Signal) :=
  ∀ j t, t < w.span → w.listen (bits j) (upper j) (state bits upper j) t →
    (input j t == w.high) = w.above (upper j) t

def line (v : Worker) (ph : History) (k : Nat) : Signal :=
  fun j t => v.profile.releases (ph (if t+k < v.span then j else j+1) ((t+k)%v.span))

variable {bits upper : Row} {input : Signal} {ph : History}

theorem Run.frame (r : Run w bits input ph) (ok : Correct w bits upper input)
    (init : ph j 0 = w.init (state bits upper j)) (time : t ≤ w.span) :
    ph j t = w.q (bits j) (upper j) (state bits upper j) t := by
  induction t
  · exact init
  rename_i t ih
  rw [r.step _ _ time,ih (by omega),Worker.q]
  by_cases yes : w.listen (bits j) (upper j) (state bits upper j) t
  · rw [ok _ _ time yes]
  unfold Worker.listen at yes
  unfold tick; split <;> split <;> first | rfl | simp_all

theorem Run.correct (r : Run w bits input ph) (h : Implements w)
    (ok : Correct w bits upper input) : Agrees w bits upper ph := by
  intro j; induction j
  · exact fun _ hi => r.frame ok r.start hi
  rename_i j ih
  intro t time; apply r.frame ok _ time
  rw [r.join,ih _ (Nat.le_refl _),h.final,state]

theorem Fits.connect (link : Fits v w k) (prior : Agrees v bits upper ph)
    (next : Row) : Correct w next (row bits upper) (line v ph k) := by
  intro j t time heard
  have pos : 0 < v.span := by have := link.size; omega
  unfold line
  rw [prior _ _ (Nat.le_of_lt (Nat.mod_lt _ pos))]
  have eq : v.span = w.span := link.size.symm
  rw [eq]
  apply link.feed _ time _ _ _ heard
  intro earlier; rw [if_pos earlier]; rfl

theorem Agrees.read (prior : Agrees v bits upper ph) (tap : Reads v t level)
    (early : t ≤ v.span) (j : Nat) :
    (v.profile.releases (ph j t) == level) = row bits upper j := by
  rw [prior _ _ early]
  have eq := tap (bits j) (upper j) (state bits upper j)
  unfold Worker.send at eq; unfold row; rw [eq]; cases level <;> simp

end Pinwheel.Collective.Alignment
