import Pinwheel.Collective.Rate
import Pinwheel.Program.StreamingReadySession
import Pinwheel.Program.StreamingReadyControl
import Pinwheel.Program.StreamingReadyWait

/-! Capacity of one receiver through the actual depth-two session.
The window starts just before the first capture and ends just before
the last. All earlier captures are nonfinal. -/
namespace Pinwheel.Collective.Rate
open Pinwheel.Program.StreamingReady
open Pinwheel.Program

def held (s : State 1) := 32 * s.rx.count.val + s.rxUsed.toNat
def served (s : State 1) (i : Input) := s.rx.willPop (s.hostPop i)

structure Live (s : State 1) (i : Input) : Prop where
  busy : s.phase.busy
  ordinary : i.Runtime
  timed : s.timedOut = false
  more : s.captures → s.remaining ≠ 1#16

theorem balance (p : Program) (s : State 1) (i : Input) (ok : s.Structural)
    (live : Live s i) :
    held (step p i s) + 32 * (served s i).toNat = held s + s.captures.toNat := by
  rw [step_busy_eq_clock p s i live.ordinary live.busy]
  have enough : (served s i).toNat ≤ s.rx.count.val := by
    cases e : served s i
    · simp
    simp only [served, Streaming.Queue.willPop, Streaming.Queue.readable, Bool.and_eq_true, bne_iff_ne] at e
    change 1 ≤ _
    omega
  simp only [held, clock, Streaming.Queue.tick_count, enginePush_credit _ ok,
    (engine_rx_fields p s).2.1, live.timed, Bool.false_eq_true, if_false]
  rw [show s.rx.willPop (s.hostPop i) = served s i from rfl]
  have lim := ok.rxUsed
  cases take : s.captures
  · cases pop : served s i <;> simp [State.enginePush, live.timed, State.emittingCapture, take,
    pop] at enough ⊢ <;> omega
  have more := live.more take
  by_cases full : s.rxUsed = 31#6
  all_goals cases pop : served s i <;> simp [State.enginePush, live.timed, State.emittingCapture,
    take, full, more, pop, BitVec.toNat_add] at enough ⊢ <;> omega

theorem room (s : State 1) (ok : s.Structural) (taking : s.captures) :
    held s ≤ 63 := by
  obtain ⟨stream,rx,phase⟩ := captures_fields _ taking
  have writable := ok.reservationCredit phase stream rx
  have place : s.rx.count.val < 2 := of_decide_eq_true writable
  have bound := ok.rxUsed
  unfold held
  omega

def count (signal : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => count signal t + (signal t).toNat

theorem grows (f : Nat → Bool) {a b : Nat} (le : a ≤ b) : count f a ≤ count f b := by
  induction b
  · simp [show a = 0 by omega]
  rename_i b ih
  rw [count]
  by_cases eq : a = b+1
  · rw [eq, count]
    exact Nat.le_refl _
  exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem last (f : Nat → Bool) (n t : Nat) (many : n < count f t) :
    ∃ k < t, f k = true ∧ n ≤ count f k := by
  induction t
  · simp [count] at many
  rename_i t ih
  by_cases prior : n < count f t
  · obtain ⟨k,lt,ev,done⟩ := ih prior
    exact ⟨k,by omega,ev,done⟩
  cases e : f t
  · simp [count, e] at many
    exact (prior many).elim
  refine ⟨t,by omega,e,?_⟩
  simp [count, e] at many
  omega

def periodic (f : Nat → Bool) (p n : Nat) :=
  ∀ j < n, f (j*p) = true ∧ ∀ t, j*p < t → t < (j+1)*p → f t = false

theorem segment (f : Nat → Bool) {a b : Nat} (lt : a < b) (now : f a = true)
    (quiet : ∀ t, a < t → t < b → f t = false) :
    count f b = count f a + 1 := by
  induction b
  · omega
  rename_i b ih
  rw [count]
  by_cases eq : a = b
  · subst b
    simp [now]
  rw [quiet b (by omega) (by omega), ih (by omega) (fun t l r => quiet t l (by omega))]
  rfl

theorem total (f : Nat → Bool) {p n : Nat} (positive : 0 < p) (pace : periodic f p n)
    (j : Nat) (limit : j ≤ n) : count f (j*p) = j := by
  induction j
  · simp [count]
  rename_i j ih
  obtain ⟨start,quiet⟩ := pace j limit
  rw [segment f (a := j*p) (by rw [Nat.succ_mul]; omega) start quiet, ih (by omega)]

structure Receiver where
  prog : Program
  atTick : Nat → Session.State 1
  pending : Nat → Bool
  pins : Nat → Session.Pins
  init : regular (atTick 0).host
  bounds : (atTick 0).core.Structural
  empty : held (atTick 0).core = 0
  powered : ∀ t, (pins t).initialize = false
  next : ∀ t, atTick (t+1) = (atTick t).step prog (pending t) (pins t)

namespace Receiver
variable (r : Receiver)

def host : History where
  state t := (r.atTick t).host
  input t := (r.atTick t).hostInput (r.pending t) (r.pins t)
  initial := r.init
  powered := r.powered
  next t := congrArg Session.State.host (r.next t)

def chip (t : Nat) := (r.atTick t).core
def request (t : Nat) := ((r.atTick t).command (r.pins t)).runtime
def bit (t : Nat) := (r.chip t).captures
def pop (t : Nat) := served (r.chip t) (r.request t)

theorem core (t : Nat) :
    r.chip (t+1) = step r.prog (r.request t) (r.chip t) := by
  exact congrArg Session.State.core (r.next t)

theorem legal (t : Nat) : (r.chip t).Structural := by
  induction t
  · exact r.bounds
  rename_i t ih
  rw [r.core]
  exact step_structural _ _ _ ih

theorem accounting (t : Nat) (live : ∀ k < t, Live (r.chip k) (r.request k)) :
    held (r.chip t) + 32 * count r.pop t = count r.bit t := by
  induction t
  · simp [count, chip, r.empty]
  rename_i t ih
  have before := ih (fun i hi => live i (by omega))
  have one := balance r.prog _ _ (r.legal t) (live t (by omega))
  rw [r.core, count, count]
  change _ + 32 * (count r.pop t + (served (r.chip t) (r.request t)).toNat) =
    count r.bit t + (r.chip t).captures.toNat
  omega

theorem staged (t : Nat) (service : r.pop t) :
    (r.host.state t).stagedRX = true ∧ 32 ≤ held (r.chip t) := by
  simp only [pop, served, Streaming.Queue.willPop, State.hostPop, Streaming.Queue.readable,
    Bool.and_eq_true, bne_iff_ne] at service
  refine ⟨service.1.2, ?_⟩
  unfold held
  omega

theorem deadline (b t n : Nat) (first : ∀ k < t, r.pop k → b ≤ k)
    (many : n < count r.pop t) : b + 245*n < t := by
  induction n generalizing t
  · obtain ⟨k,lt,pop,_⟩ := last _ _ _ many
    have := first k lt pop
    omega
  rename_i n ih
  obtain ⟨k,lt,pop,prior⟩ := last _ _ _ many
  obtain ⟨a,earlier,done,reached⟩ := last r.pop n k prior
  have gap := r.host.attempts (r.staged a done).1 earlier (r.staged k pop).1
  have right : n < count r.pop (a+1) := by
    simp [count, done]
    omega
  have minimum := ih (a+1) (fun i h => first i (by omega)) right
  split at gap <;> omega

/-- Arbitrary interarrival times. There have been at most 31 bits
before tick a. The next capture at t needs room even if it is the
last bit. Count whole chunks that must have left by then. -/
theorem capacity (a t n : Nat) (live : ∀ k < t, Live (r.chip k) (r.request k))
    (early : count r.bit a ≤ 31) (many : 64 + 32*n ≤ count r.bit t)
    (more : r.bit t) : a + 1 + 245*n < t := by
  apply r.deadline
  · intro k hk pop
    have used := r.accounting k (fun i hi => live i (by omega))
    have queued := (r.staged k pop).2
    apply Nat.lt_of_not_ge
    intro le
    have prior := grows r.bit le
    omega
  have used := r.accounting t live
  have available := room _ (r.legal t) more
  omega

def train (p length : Nat) :=
  periodic r.bit p length ∧ r.bit (length*p) = true ∧
    ∀ k < length*p, Live (r.chip k) (r.request k)

theorem periodic_bound (p n : Nat) (positive : 0 < p)
    (session : r.train p (64 + 32*n)) :
    31*p + 1 + 245*n < (64+32*n)*p := by
  apply r.capacity _ _ _ session.2.2 _ _ session.2.1
  · exact Nat.le_of_eq (total _ positive session.1 31 (by omega))
  exact Nat.le_of_eq (total _ positive session.1 _ (Nat.le_refl _)).symm

theorem one_twenty_nine : ¬ r.train 5 128 := by
  intro h
  have fail := r.periodic_bound 5 2 (by decide) h
  omega

/-- No period below eight can give 417 captures on a single engine.
The 416 earlier bits would require thirteen complete words. -/
theorem long_stream (p : Nat) (positive : 0 < p) (ok : r.train p 416) : 8 ≤ p := by
  have bound := r.periodic_bound p 11 positive ok
  omega

theorem prefix_train {p n m : Nat} (ok : r.train p n) (le : m ≤ n) : r.train p m := by
  refine ⟨fun j h => ok.1 j (Nat.lt_of_lt_of_le h le), ?_, ?_⟩
  · by_cases eq : m = n
    · exact eq.symm ▸ ok.2.1
    exact (ok.1 m (by omega)).1
  intro k hk
  exact ok.2.2 _ (Nat.lt_of_lt_of_le hk (Nat.mul_le_mul_right _ le))

theorem period_at_least_eight {p n : Nat} (positive : 0 < p) (long : 416 ≤ n)
    (ok : r.train p n) : 8 ≤ p := by
  exact r.long_stream _ positive (r.prefix_train ok long)

/-- Allow the listener to start late, finish early and skip arbitrary
slots. Measure the span from the start of this session cut to the
final capture, inclusive of that last bit in the returned count. -/
def fits (length span : Nat) : Prop :=
  length = 0 ∨ ∃ t, t ≤ span ∧ (∀ i < t, Live (r.chip i) (r.request i)) ∧
    r.bit t = true ∧ length = count r.bit t + 1

theorem volume {length span : Nat} (ok : r.fits length span) :
    length ≤ 64 + 32 * ((span+244) / 245) := by
  rcases ok with rfl | ⟨t,le,live,more,rfl⟩
  · omega
  have used := r.accounting t live
  have available := room _ (r.legal t) more
  by_cases arrived : count r.pop t = 0
  · omega
  have minimum := r.deadline 0 t (count r.pop t - 1) (by intros; omega) (by omega)
  omega

/-- At three core ticks per serial bit, even uneven work assignments
cannot reach 833 raw captures with two of these receivers. -/
theorem two_at_three {a b : Nat} (other : Receiver)
    (left : r.fits a (3*(a+b))) (right : other.fits b (3*(a+b))) :
    a + b ≤ 832 := by
  have x := r.volume left
  have y := other.volume right
  have maxPops : (3*(a+b)+244)/245 ≤ 11 := by
    omega
  omega

end Receiver
end Pinwheel.Collective.Rate
