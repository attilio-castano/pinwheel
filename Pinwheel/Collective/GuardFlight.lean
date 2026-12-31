import Pinwheel.Collective.DrainProfile

/-! An event interface to an ordinary guarded stream. The index t
denotes the raw input sample. An unbounded wait ends on the first
true sample at or after eligibility. Record every pre-edge drive
and the precise final BUSY fall. -/
namespace Pinwheel.Collective.Cycle.Profile

open Program.StreamingReady Pipeline Feedback
open Feedback.Drain (Fell Tracks)

variable {a f t u n i q : Nat} {p : Program} {h : Execution a p} {d : Profile}

def Live (d : Profile) (h : Execution a p) (t q n : Nat) : Prop :=
  d.live (h.state (t+2)) q n ∧ (h.state (t+2)).pc = 0

def gap (d : Profile) := d.lo.val+2

def wake (d : Profile) (t : Nat) := t+d.stride+2-d.gap

/-- For every clock of a nonfinal match the output is low
except for a release on the last gap clocks. -/
def Output (d : Profile) (h : Execution a p) (f t : Nat) : Prop :=
  ∀ i, f+2 ≤ i → i < t+d.stride+2 →
    (h.state i).pins = if d.wake t ≤ i then {} else held

theorem enter (cut : Comparison.Fetch (h.state (f+1)) 0)
    (row : p.fetch 0 = some d.instruction) (pos : 0 < n)
    (zero : (h.state (f+1)).countdown = 0)
    (load : (h.state (f+1)).remaining.toNat = n) : d.Live h f d.gap n := by
  have nz : (h.state (f+1)).remaining ≠ 0#16 := by intro z; simp [z] at load; omega
  rw [Live, ticking h (t := f+1) (by simp [cut.1, Phase.busy])]
  simp [live, clock, engine, cut.1, cut.2, row, nz, instruction, down, stage,
    gap, stride, releases, load, zero, Program.Streaming.Cell.basePins]
  omega

theorem Live.until (now : d.Live h f q n) (pos : 0 < n) (le : i ≤ q) :
    d.Live h (f+i) (q-i) n := by
  induction i
  · exact now
  rename_i i ih
  have old := ih (by omega)
  have neq : q-i ≠ 0 := by omega
  refine ⟨?_, stays old.1 pos old.2⟩
  have no := beq_eq_false_iff_ne.mpr neq
  have next := advance (c := d) (h := h) (q := q-i) (t := f+i) pos (by simpa [no] using old.1)
  simpa [tick, no, Nat.sub_sub, Nat.add_assoc] using next

theorem initial (cut : Comparison.Fetch (h.state (f+1)) 0)
    (row : p.fetch 0 = some d.instruction) (pos : 0 < n)
    (zero : (h.state (f+1)).countdown = 0)
    (load : (h.state (f+1)).remaining.toNat = n) : d.Live h (f+d.gap) 0 n := by
  simpa using (enter cut row pos zero load).until pos (Nat.le_refl _)

theorem Live.wait (now : d.Live h f 0 n) (pos : 0 < n)
    (le : f ≤ t) (miss : ∀ i, f ≤ i → i < t → d.matchAt h i = false) : d.Live h t 0 n := by
  induction le
  · exact now
  rename_i i le ih
  have old := ih fun k a b => miss k a (by omega)
  have no := miss i le (by omega)
  refine ⟨?_, stays old.1 pos old.2⟩
  have next := advance (c := d) (h := h) (q := 0) (t := i) pos (by simpa [no] using old.1)
  simpa [tick, no] using next

theorem Live.beginHigh (now : d.Live h t 0 (n+1)) (pos : 0 < n)
    (hit : d.matchAt h t) : d.Live h (t+1) (d.stride-1) n := by
  refine ⟨?_, stays now.1 (by omega) now.2⟩
  have next := advance (c := d) (h := h) (q := 0) (t := t) pos (by simpa [hit, Nat.add_comm 1] using now.1)
  simpa [tick, hit] using next

theorem Live.next (now : d.Live h f 0 (n+1)) (pos : 0 < n)
    (first : Match h d.guard f t) : d.Live h (t+d.stride) 0 n := by
  have active := now.wait (by omega) first.1 first.2.2
  have high := active.beginHigh pos first.2.1
  have next := high.until pos (Nat.le_refl _)
  rwa [show t+1+(d.stride-1) = t+d.stride by unfold stride; omega, Nat.sub_self] at next

theorem Live.before (now : d.Live h f 0 n) (pos : 0 < n) (first : Match h d.guard f t)
    (lo : f+2 ≤ i) (hi : i ≤ t+2) : (h.state i).pins = held := by
  have waiting := now.wait pos (t := i-2) (by omega) (fun k a b => first.2.2 k a (by omega))
  rw [show i = i-2+2 by omega]
  simpa [releases] using waiting.1.2.2.2.2.2

theorem Live.output (now : d.Live h f 0 (n+1)) (pos : 0 < n)
    (first : Match h d.guard f t) : d.Output h f t := by
  intro i lo hi
  by_cases pre : i ≤ t+2
  · rw [now.before (by omega) first lo pre, if_neg (by unfold wake gap stride; omega)]
  have active := now.wait (by omega) first.1 first.2.2
  have high := active.beginHigh pos first.2.1
  have here := high.until pos (i := i-(t+3)) (by omega)
  have pin := here.1.2.2.2.2.2
  rw [show t+1+(i-(t+3))+2 = i by omega] at pin
  rw [pin]
  simp only [releases, decide_eq_true_eq, wake, gap]
  split
  · exact (if_pos (by omega)).symm
  exact (if_neg (by omega)).symm

private theorem Live.last (now : d.Live h t 0 1) (hit : d.matchAt h t)
    (bound : i+d.gap < d.stride) :
    Tracks p d (h.state (t+3+i)) (d.stride-1-i) 0 0 := by
  induction i
  · exact Drain.lastEnter now.1 now.2 hit
  rename_i i ih
  have old := ih (by omega)
  unfold gap at bound
  rw [Tracks, if_pos (Or.inr (by omega))] at old
  have next := Drain.lastHigh old.1 old.2 (by omega)
  simpa [Nat.sub_sub, Nat.add_assoc] using next

theorem Live.lastFetch (active : d.Live h t 0 1) (hit : d.matchAt h t) :
    Drain.Fetch (h.state (d.wake t)) 1 := by
  have lim : d.gap < d.stride := by unfold stride gap; omega
  have done := active.last hit (i := d.stride-1-d.gap) (by omega)
  rw [show t+3+(d.stride-1-d.gap) = d.wake t by unfold wake; omega,
    show d.stride-1-(d.stride-1-d.gap) = d.gap by omega] at done
  simp only [Tracks, gap, Nat.lt_irrefl, or_self, if_false, if_true] at done
  exact done

theorem Live.finishPins (now : d.Live h f 0 1) (first : Match h d.guard f t) :
    ∀ i, f+2 ≤ i → i < d.wake t → (h.state i).pins = held := by
  have active := now.wait (by omega) first.1 first.2.2
  intro i lo hi
  by_cases pre : i ≤ t+2
  · exact now.before (by omega) first lo pre
  unfold wake gap at hi
  have seen := active.last first.2.1 (i := i-(t+3)) (by unfold gap; omega)
  rw [Tracks, if_pos (Or.inr (by omega)), show t+3+(i-(t+3)) = i by omega] at seen
  have pin := seen.1.2.2.2.2.2
  rw [pin]
  apply if_neg
  simp only [releases, decide_eq_true_eq]
  omega

theorem Live.finish (now : d.Live h f 0 1) (first : Match h d.guard f t)
    (row : p.fetch 1 = some .halt) : Fell h (d.wake t) ∧
    ∀ i, f+2 ≤ i → i < d.wake t → (h.state i).pins = held := by
  have active := now.wait (by omega) first.1 first.2.2
  have done := active.lastFetch first.2.1
  exact ⟨(Drain.Fetch.done (h := h) (t := d.wake t) done row).1,now.finishPins first⟩

theorem start (row : p.fetch 0 = some d.instruction)
    (cmd : (h.input f).command = 3) (ok : (h.state f).canStart (h.input f))
    (load : (h.input f).startCount.toNat = n) (pos : 0 < n) :
    d.Live h (f+d.gap) 0 n := by
  have eq : h.state (f+1) = (h.state f).start p (h.input f) := by
    rw [h.transition]
    simp [Program.StreamingReady.step, (h.runtime f).1, cmd, ok]
  exact initial (h := h) (f := f) (by rw [eq]; exact ⟨rfl, rfl⟩) row pos
    (by rw [eq]; rfl) (by rw [eq]; exact load)

theorem search (d : Profile) (h : Execution a p) (f u : Nat) :
    (∃ t, t < u ∧ Match h d.guard f t) ∨
    ∀ i, f ≤ i → i < u → d.matchAt h i = false := by
  induction u
  · exact Or.inr fun _ _ e => by omega
  rename_i u ih
  rcases ih with ⟨t, le, first⟩ | no
  · exact Or.inl ⟨t, by omega, first⟩
  by_cases yes : f ≤ u ∧ d.matchAt h u
  · exact Or.inl ⟨u, by omega, yes.1, yes.2, no⟩
  right
  intro i lo hi
  by_cases eq : i = u
  · subst i; simpa [lo] using yes
  exact no i lo (by omega)

theorem byTime (lo : f ≤ u) (yes : d.matchAt h u) :
    ∃ t, t ≤ u ∧ Match h d.guard f t := by
  rcases d.search h f (u+1) with ⟨t, hi, first⟩ | no
  · exact ⟨t, by omega, first⟩
  have := no u lo (by omega)
  simp [yes] at this

/-- Even without knowing the next match, no return pulse can
start before this deadline. The last hit may begin the drain. -/
theorem Live.mute (now : d.Live h f 0 n) (pos : 0 < n)
    (row : p.fetch 1 = some .halt) (lo : f+2 ≤ i) (hi : i < d.wake f) :
    (h.state i).pins = held := by
  rcases d.search h f i with ⟨t, _, first⟩ | no
  · have bound : i < d.wake t := by have := first.1; unfold wake at *; omega
    rcases n with _ | n
    · omega
    cases n
    · exact (now.finish first row).2 i lo bound
    rw [now.output (by omega) first i lo (by unfold wake at bound; omega), if_neg (by omega)]
  have eq := now.wait (t := i-2) pos (by omega) (fun k a b => no k a (by omega))
  rw [show i = i-2+2 by omega]
  simpa [releases] using eq.1.2.2.2.2.2

theorem Live.pulse (now : d.Live h f 0 (n+1)) (pos : 0 < n)
    (first : Match h d.guard f t) (row : p.fetch 1 = some .halt)
    (lo : f+2 ≤ i) (hi : i < d.wake (t+d.stride)) :
    (h.state i).pins = if d.wake t ≤ i ∧ i < t+d.stride+2 then {} else held := by
  by_cases next : i < t+d.stride+2
  · simpa only [next, and_true] using now.output pos first i lo next
  simp only [next,and_false,if_false]
  exact (now.next pos first).mute pos row (by omega) hi

theorem Live.drain (now : d.Live h f 0 (n+1))
    (tail : ∀ i, f ≤ i → i ≤ f+d.stride*n → d.matchAt h i)
    (row : p.fetch 1 = some .halt) : Fell h (d.wake (f+d.stride*n)) := by
  induction n generalizing f
  · simpa using (now.finish ⟨Nat.le_refl _, tail f (by omega) (by omega), fun _ _ _ => by omega⟩ row).1
  rename_i n ih
  have first : Match h d.guard f f :=
    ⟨Nat.le_refl _, tail f (by omega) (by omega), fun _ _ _ => by omega⟩
  rw [Nat.mul_succ, show f+(d.stride*n+d.stride) = f+d.stride+d.stride*n by omega] at tail ⊢
  exact ih (now.next (by omega) first) (fun i lo hi => tail i (by omega) hi)

end Pinwheel.Collective.Cycle.Profile
