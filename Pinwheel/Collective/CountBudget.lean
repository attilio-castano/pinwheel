import Pinwheel.Collective.CountWire

/-! Derive each bulk request from a rising edge of D and prove
the deadlines even for an arbitrary, data-dependent succession
of short and long cells. Packet acceptance remains a hypothesis. -/
namespace Pinwheel.Collective.Duration

open Program.StreamingReady Pipeline

variable {z : Pins} {a i j k n t r : Nat} {cs : List (Column r)} {g : Group r a 0 z}

def R (cs : List (Column r)) (j : Nat) := 337+duration (cs.take j)

theorem add (xs ys : List (Column r)) :
    duration (xs++ys) = duration xs + duration ys := by
  simp [duration, count, List.countP_append]
  omega

theorem span (le : i ≤ j) (hi : j ≤ cs.length) :
    R cs i + 5*(j-i) ≤ R cs j ∧ R cs j ≤ R cs i + 6*(j-i) := by
  have eq : cs.take j = cs.take i ++ (cs.drop i).take (j-i) := by
    rw [← List.take_add, Nat.add_sub_of_le le]
  unfold R
  rw [eq, add]
  have h : count ((cs.drop i).take (j-i)) ≤ ((cs.drop i).take (j-i)).length := List.countP_le_length
  simp only [duration, List.length_take, List.length_drop] at h ⊢
  omega

theorem window (hi : i ≤ cs.length) :
    337+5*i ≤ R cs i ∧ R cs i ≤ 337+6*i := by
  simpa [show R cs 0 = 337 by simp [R, duration, count]] using span (Nat.zero_le i) hi

theorem next (ok : j < cs.length) :
    R cs (j+1) = cutoff 0 cs[j] (R cs j) + 4 := by
  unfold R
  rw [List.take_succ_eq_append_getElem ok, add, step]
  simp only [cutoff, wait, show duration ([] : List (Column r)) = 0 by simp [duration, count]]
  cases all cs[j] <;> simp <;> omega

theorem line (wave : Wave g 337 cs) (s : Fin r)
    (ok : j < cs.length) (lo : R cs j ≤ t) (hi : t < R cs (j+1)) :
    guard.matches ((g.node s).input t).rawInputs ↔ cutoff 0 cs[j] (R cs j) ≤ t := by
  rw [next ok] at hi
  have one := wave s j ok
  simpa [shortest, R] using one t (by simpa [shortest, R] using lo)
    (by simpa [shortest, R] using hi)

def Rising (q : Node a 0 z) (t : Nat) :=
  guard.matches (q.input (t-1)).rawInputs ∧ ¬guard.matches (q.input t).rawInputs

theorem rises (wave : Wave g 337 cs) (s : Fin r) (ok : j+1 < cs.length)
    (lo : R cs j < t) (hi : t ≤ R cs (j+1)) :
    Rising (g.node s) t ↔ t = R cs (j+1) := by
  have now : j < cs.length := by omega
  have prev := line wave s now (t := t-1) (by omega) (by omega)
  unfold Rising
  rw [prev]
  by_cases eq : t = R cs (j+1)
  · have later := (bounds 0 cs[j+1] (R cs (j+1))).2.1
    have longer := next ok
    rw [line wave s ok (by omega) (by omega)]
    have short := next now
    omega
  rw [line wave s now (by omega) (by omega)]
  omega

def request (cs : List (Column r)) (j : Nat) :=
  if j = 0 then 245 else max 493 (R cs (64*j-42)+1)
def credit (cs : List (Column r)) (i : Nat) :=
  request cs (i/64) + 92 + i%64/32

theorem admission (valid : j+1 < chunks cs.length) :
    R cs (64*j+32) + 31 ≤ request cs (j+1) + 90 := by
  unfold chunks at valid
  have pop := (span (cs := cs) (i := 64*(j+1)-42) (j := 64*j+32) (by omega) (by omega)).2
  simp only [request, Nat.succ_ne_zero, if_false]
  omega

theorem periods (valid : j+1 < chunks cs.length) :
    request cs j + 248 ≤ request cs (j+1) := by
  unfold chunks at valid
  have low := (window (cs := cs) (i := 64*(j+1)-42) (by omega)).1
  have gap := (span (cs := cs) (i := 64*j-42) (j := 64*(j+1)-42) (by omega) (by omega)).1
  unfold request
  split <;> split <;> omega

theorem latest (valid : j < chunks cs.length) :
    request cs j+248 ≤ release cs.length := by
  unfold chunks at valid
  have hi := (window (cs := cs) (i := 64*j-42) (by omega)).2
  unfold release chunks close request
  split <;> omega

theorem onTime (valid : i < cs.length) :
    337 ≤ credit cs i ∧ credit cs i ≤ R cs i := by
  have low := (window (Nat.le_of_lt valid)).1
  have gap := (span (cs := cs) (i := 64*(i/64)-42) (j := i) (by omega) (by omega)).1
  unfold credit request
  split <;> omega

structure Posted (g : Group r a 0 z) (cs : List (Column r)) : Prop where
  packet : ∀ s j, j < cs.length →
    ((g.log s).record 337).consumed ++ row (cs.take (j+1)) s <+:
      ((g.log s).record (credit cs j)).accepted
  quiet : ∀ s k, 337 ≤ k → k < R cs cs.length → ((g.node s).input k).command = 0

theorem Posted.supplied (q : Posted g cs) : Feed g 337 cs := by
  intro s j valid
  have bound := onTime valid
  have last := (span (i := j) (cs := cs) (j := cs.length) (by omega) (Nat.le_refl _)).1
  change _ <+: ((g.log s).record (337+clocks 0 (cs.take j))).accepted
  rw [shortest]
  suffices more : ∀ k, credit cs j ≤ k → k ≤ R cs j →
      ((g.log s).record (credit cs j)).accepted <+: ((g.log s).record k).accepted from
    (q.packet s j valid).trans (more _ bound.2 (Nat.le_refl _))
  intro k lo hi
  induction lo
  · exact List.prefix_refl _
  rename_i k low ih
  change credit cs j ≤ k at low
  have quiet := q.quiet s k (by omega) (by omega)
  apply List.IsPrefix.trans (ih (by omega))
  rw [Ledger.record]
  simp [BitTrace.step, ((g.node s).runtime k).1, quiet, BitTrace.clock]

/-! Fixed scripts. Measure data in whole 32-bit FIFO entries, rounding
a possible last short push up to one entry. No stalls, no rejected
requests. The all-one input delays pop n+m-3 as much as possible.
The all-zero input makes the first bit of this request due earliest. -/
namespace Fixed

def entries (both : Bool) := if both then 2 else 1

def first (n free : Nat) (both : Bool) :=
  let total := n + entries both
  max free (if total < 3 then 0 else 337+6*(32*(total-3))+1-90)

def due (n : Nat) := 337+5*(32*n)

def legal : Nat → Nat → List (Nat × Bool) → Bool
  | _, _, [] => true
  | n, free, (t, both)::xs =>
      decide (first n free both ≤ t ∧ t+92 ≤ due n) &&
      legal (n + entries both) (t+248) xs

def total (xs : List (Nat × Bool)) := (xs.map fun x => entries x.2).sum

/-- Earliest available frame start after n entries. -/
private def bound (n : Nat) := [245,493,493,741,741,989,1072,1264,1512,1760][n]?.getD 0

private theorem check : ∀ n : Fin 10, ∀ both : Bool,
    first n.val (bound n.val) both + 92 ≤ due n.val →
    n.val + entries both < 10 ∧
      bound (n.val + entries both) ≤ first n.val (bound n.val) both + 248 := by
  decide +kernel

private theorem invariant {xs : List (Nat × Bool)} {free : Nat}
    (ok : legal n free xs) (nr : n < 10) (early : bound n ≤ free) :
    n + total xs < 10 := by
  induction xs generalizing free n
  · simpa [total] using nr
  rename_i x xs ih
  obtain ⟨t, both⟩ := x
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ok
  have before : first n (bound n) both ≤ t := by
    apply Nat.le_trans _ ok.1.1
    unfold first
    dsimp only
    omega
  have step : n+entries both < 10 ∧ bound (n+entries both) ≤ first n (bound n) both + 248 :=
    check ⟨n, nr⟩ both (Nat.le_trans (Nat.add_le_add_right before 92) ok.1.2)
  have next := ih ok.2 step.1 (by omega)
  simpa [total, Nat.add_assoc] using next

theorem upper {xs : List (Nat × Bool)} (ok : legal 0 245 xs) : 32*total xs ≤ 288 := by
  have := invariant ok (by decide) (by decide)
  omega

def full := [(245,true),(493,true),(741,false),(1016,true),(1264,false),(1512,false)]

theorem attainable : legal 0 245 full ∧ 32*total full = 288 := by
  decide +kernel

end Fixed
end Pinwheel.Collective.Duration
