import Pinwheel.Collective.HistogramWave

/-! From the start of a calendar through both BUSY falls and the
halt of the reader. The decoder does not need sender skew or the tail origin f. -/
namespace Pinwheel.Collective.Histogram

open Program.StreamingReady Pipeline
open Feedback.PairClock (pack)

variable {a t f i u c e q l r : Nat} {p d z : Program}
  {h : Execution a p} {k : Execution a d} {s : Execution a z}
variable {n : Nat} {σ : Skew} {x : Slot} {xs : List Slot} {v : BitVec 2} {u₁ u₂ : List Bool}

open Cycle (hits act)

def creditC (n g : Nat) := (n+1)*g+1
def creditE (n g : Nat) := n*g+1
def origin (t n g : Nat) := t + period n * g
def deadline (t n g : Nat) := origin t n g + 10 + 4*(creditC n g + creditE n g)

structure Run (h : Execution a p) (k : Execution a d) (s : Execution a z)
    (t f n : Nat) (σ : Skew) (xs : List Slot) : Prop where
  size : 2 ≤ n
  nonempty : 0 < xs.length
  c : Observer p
  e : Observer d
  startC : Ready h 1 t 0 (creditC n xs.length)
  startE : Ready k 2 t 0 (creditE n xs.length)
  data : Wave h k n σ t xs
  tail : Tail h k s (origin t n xs.length) f σ.a₁

theorem reserves (size : 2 ≤ n) (xs : List Slot) (σ : Skew) :
    ∃ l r, 0 < l ∧ 0 < r ∧ creditC n xs.length = hits 4 0 (cx n σ xs) + l ∧
      creditE n xs.length = hits 4 0 (ex n σ xs) + r := by
  have price := budgets (n := n) (census xs) (by omega)
  have p := (cTotal size σ xs).1
  have q := (eTotal size σ xs (q := 0) (by decide)).1
  rw [← p,← q] at price
  unfold InBox at price
  rw [← Int.natCast_one,← Int.natCast_add,← Int.natCast_mul,← Int.natCast_mul] at price
  refine ⟨creditC n xs.length-hits 4 0 (cx n σ xs),creditE n xs.length-hits 4 0 (ex n σ xs),?_⟩
  unfold creditC creditE
  omega

theorem Run.space (run : Run h k s t f n σ xs) : t+2 ≤ f := by
  have floor := run.tail.start
  have le : 4 ≤ period n * xs.length := Nat.le_trans
    (show 4 ≤ period n by have := run.size; unfold period; omega)
    (Nat.le_mul_of_pos_right _ run.nonempty)
  unfold origin at floor
  omega

theorem Run.pay (run : Run h k s t f n σ xs) (pl : 0 < l) (pr : 0 < r)
    (cl : creditC n xs.length = hits 4 0 (cx n σ xs) + l)
    (er : creditE n xs.length = hits 4 0 (ex n σ xs) + r)
    (ct : c = leftStop (origin t n xs.length) σ.a₁ l)
    (et : e = rightStop c r) : Answer h k s c e := by
  obtain ⟨lc,le⟩ := run.data.seen run.size
  have a := run.startC
  have b := run.startE
  rw [cl] at a
  rw [er] at b
  obtain ⟨u,silent⟩ := a.consume pl lc
  have v := (b.consume pr le).1
  obtain ⟨_,zero,len⟩ := cTotal run.size σ xs
  obtain ⟨_,small,width⟩ := eTotal run.size σ xs (q := 0) (by decide)
  rw [zero,len] at u
  rw [len] at silent
  rw [width] at v
  rw [et,ct]
  apply run.tail.answer run.c run.e pl pr small u _ v
  exact fun i lo hi => silent i (Nat.le_trans run.space lo) hi

theorem decodeTimes (size : 2 ≤ n) (fits : (xs.length : Int) < first n)
    (cl : creditC n xs.length = hits 4 0 (cx n σ xs) + l)
    (er : creditE n xs.length = hits 4 0 (ex n σ xs) + r)
    (ct : c = leftStop t σ.a₁ l) (et : e = rightStop c r) :
    read n xs.length 4 t c e = bins xs := by
  have lhs := congrArg Int.ofNat cl
  have rhs := congrArg Int.ofNat er
  simp only [creditC,creditE,Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one,
    Int.natCast_mul,(cTotal size σ xs).1,(eTotal size σ xs (q := 0) (by decide)).1] at lhs rhs
  refine readout (census xs) fits (u := σ.a₁) (w := 0) (by omega)
    (by have := σ.a; omega) (by decide) (by decide) ?_ ?_
  · unfold leftStop at ct
    omega
  unfold rightStop at et
  omega

theorem Run.histogram (run : Run h k s t f n σ xs)
    (fits : (xs.length : Int) < first n) :
    ∃ c e, Answer h k s c e ∧ e+4 ≤ deadline t n xs.length ∧
      read n xs.length 4 (origin t n xs.length) c e = bins xs := by
  obtain ⟨l,r,pl,pr,cl,er⟩ := reserves run.size xs σ
  refine ⟨_,_,run.pay pl pr cl er rfl rfl,?_,decodeTimes run.size fits cl er rfl rfl⟩
  have := σ.a
  unfold deadline rightStop leftStop
  omega

theorem Run.full (run : Run h k s t f 32 σ xs) (le : xs.length ≤ 1985) :
    creditC 32 xs.length ≤ 65535 ∧ creditE 32 xs.length ≤ 65535 ∧
      ∃ c e, Answer h k s c e ∧ e+4 ≤ deadline t 32 xs.length ∧
        read 32 xs.length 4 (origin t 32 xs.length) c e = bins xs := by
  refine ⟨?_,?_,run.histogram (show (xs.length : Int) < 2047 by omega)⟩
  · unfold creditC
    omega
  unfold creditE
  omega

end Pinwheel.Collective.Histogram
