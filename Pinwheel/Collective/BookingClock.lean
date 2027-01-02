import Pinwheel.Collective.BookingDay

/-! Compose whole dates, using a public count and fixed launch.
The endpoint is the BUSY fall in the Ready execution
model, plus the individual pre-edge drives that carry the choices. -/
namespace Pinwheel.Collective.Booking

open Program.StreamingReady Cycle Pipeline
open Feedback.Drain (Fell)

def Dates (m D : Nat) (c : Profile) (signal : Nat → Bool) (a : Nat) : List Day → Prop
  | [] => True
  | d::ds => Line m D c signal a d ∧ Dates m D c signal (a+duration c) ds

def Echo (m D : Nat) (c : Profile) (h : Execution b p) (a x : Nat) : List Day → Prop
  | [] => True
  | d::ds => Replies m D c h a (x % width m) d ∧
      Echo m D c h (a+duration c) (step m x d) ds

def finish (c : Profile) (a n : Nat) := a+n*duration c

def budget (m n cap : Nat) := 2+n+cap/width m

def latest (m : Nat) (c : Profile) (n : Nat) := (2+n/width m)*c.stride+1-c.gap

/-- a is the first nominal boundary. The timing reference for readout
is finish+1. Set x=0 and cap=length for a fresh schedule. For a panel
of initial stages use cap=length+width-1 and vary just the launch time. -/
structure Setup (m D : Nat) (c : Profile) (h : Execution b p)
    (f a x cap : Nat) (ds : List Day) : Prop where
  index : x < width m
  capacity : x+ds.length ≤ cap
  stream : p.fetch 0 = some c.instruction
  halt : p.fetch 1 = some .halt
  command : (h.input f).command = 3
  ready : (h.state f).canStart (h.input f)
  count : (h.input f).startCount.toNat = budget m ds.length cap
  head : f+c.gap+x*c.gap ≤ a
  blocked : ∀ i, f+c.gap ≤ i → i+x*c.gap < a → c.matchAt h i = false
  arm : c.matchAt h (a-x*c.gap+D)
  drain : ∀ i, finish c a ds.length + c.gap ≤ i →
    i ≤ finish c a ds.length+1 + latest m c cap+D → c.matchAt h i

structure Play (m D : Nat) (c : Profile) (h : Execution b p)
    (f a x cap : Nat) (ds : List Day) : Prop extends Setup m D c h f a x cap ds where
  dates : Dates m D c (c.matchAt h) a ds

structure Answer (m D : Nat) (c : Profile) (h : Execution b p)
    (a x cap : Nat) (ds : List Day) : Prop where
  actions : Echo m D c h a x ds
  time : ∃ t, Fell h t ∧ Within D (finish c a ds.length+1 + latest m c cap)
    (t + best m ds x * c.gap)

variable {b a cap D m j i x f t u n : Nat} {p : Program} {h : Execution b p}
variable {c : Profile} {ds : List Day}

theorem walk (cfg : Layout m D c) (row : p.fetch 1 = some .halt)
    (data : Dates m D c (c.matchAt h) a ds) {k : Nat} (start : Aligned m D c h a x k)
    (pos : 0 < n) (bill : k + x / width m = n + ds.length + best m ds x / width m) :
    Echo m D c h a x ds ∧ Aligned m D c h (finish c a ds.length) (best m ds x) n := by
  induction ds generalizing a x k
  · simp [best] at bill
    simpa [Echo, finish, best, bill] using start
  rename_i d ds ih
  obtain ⟨line, rest⟩ := data
  rw [cons, List.length_cons] at bill
  have done := Nat.div_le_div_right (c := width m) (progress m (step m x d) ds).1
  let left := n + ds.length + best m ds (step m x d) / width m - step m x d / width m
  have rem : n ≤ left := by unfold left; omega
  obtain ⟨read, after⟩ := day cfg line row start (n := left) (by omega) (by unfold left; omega)
  obtain ⟨reads, last⟩ := ih rest after (by unfold left; omega)
  refine ⟨⟨read,reads⟩, ?_⟩
  rw [List.length_cons,cons, show finish c a (ds.length+1) = finish c (a+duration c) ds.length by
    unfold finish; rw [Nat.succ_mul]; omega]
  exact last

theorem Play.launch (cfg : Layout m D c) (go : Play m D c h f a x cap ds) :
    Aligned m D c h a x (1+ds.length+cap/width m) := by
  have nonneg := Nat.zero_le (cap / width m)
  have ready := Profile.start go.stream go.command go.ready go.count (by unfold budget; omega)
  have start := go.head
  obtain ⟨u,hi,first⟩ := Profile.byTime (f := f+c.gap) (by omega) go.arm
  have lo : a ≤ u+x*c.gap := by
    apply Nat.le_of_not_gt
    intro early
    have no := go.blocked u first.1 early
    have yes : c.matchAt h u := first.2.1
    simp [yes] at no
  refine ⟨u+c.stride, ?_, ?_⟩
  · have reach := Nat.mul_le_mul_right c.gap (Nat.le_of_lt go.index)
    rw [Within,stamp,Nat.mod_eq_of_lt go.index,slot,Nat.sub_mul,← cfg.stride]
    rw [← cfg.stride] at reach
    omega
  rw [show budget m ds.length cap = 1+ds.length+cap/width m+1 by unfold budget; omega] at ready
  exact ready.next (by omega) first

theorem conservation (cfg : Layout m D c) (x : Nat) :
    slot m (x%width m)*c.gap + x*c.gap = c.stride + c.stride*(x/width m) := by
  have eq : slot m (x%width m) + x = width m + width m*(x/width m) := by
    have := Nat.mod_lt x cfg.pos
    have := Nat.div_add_mod x (width m)
    unfold slot
    omega
  rw [← Nat.add_mul, eq, Nat.add_mul, Nat.mul_right_comm, ← cfg.stride]

theorem time (cfg : Layout m D c) (le : x ≤ n)
    (ready : Within D (stamp c a (slot m (x%width m))) f) :
    Within D (a+1+latest m c n)
      (c.wake (f+c.stride*(n/width m - x/width m)) + x*c.gap) := by
  have ledger := conservation cfg x
  have count : n/width m = (n/width m-x/width m) + x/width m :=
    (Nat.sub_add_cancel (Nat.div_le_div_right le)).symm
  have sum := congrArg (c.stride * ·) count
  rw [Nat.mul_add] at sum
  have room : c.gap < c.stride := by unfold Profile.stride Profile.gap; omega
  unfold Within at ready ⊢
  unfold stamp at ready
  unfold latest Profile.wake
  rw [Nat.mul_comm (2+_), Nat.mul_add c.stride 2, Nat.mul_two]
  omega

theorem schedule (cfg : Layout m D c) (go : Play m D c h f a x cap ds) :
    Answer m D c h a x cap ds := by
  have limit := Nat.le_trans (progress m x ds).2 go.capacity
  have le := Nat.div_le_div_right (c := width m) limit
  obtain ⟨acts, u, hit, live⟩ := walk cfg go.halt go.dates (go.launch cfg)
    (n := cap / width m - best m ds x / width m + 1) (Nat.succ_pos _)
    (by rw [Nat.div_eq_of_lt go.index]; omega)
  have bound := time cfg limit hit
  refine ⟨acts, _, live.drain ?_ go.halt, bound⟩
  intro i lo hi
  apply go.drain
  · have first := (stamp_bounds cfg (Nat.mod_lt (best m ds x) cfg.pos) (finish c a ds.length)).1
    exact Nat.le_trans first (Nat.le_trans hit.1 lo)
  have room : c.gap < c.stride := by unfold Profile.gap Profile.stride; omega
  have deadline := bound.2
  unfold Profile.wake at deadline
  omega

theorem slack (cfg : Layout m D c) (cap : Nat) :
    cap*c.gap + c.stride + 1 ≤ latest m c cap := by
  have eq := conservation cfg cap
  have room : c.gap ≤ slot m (cap%width m)*c.gap := by
    have pos : 1 ≤ slot m (cap%width m) := by
      have := Nat.mod_lt cap cfg.pos
      unfold slot
      omega
    simpa using Nat.mul_le_mul_right c.gap pos
  unfold latest
  rw [Nat.mul_comm (2+_), Nat.mul_add c.stride 2, Nat.mul_two]
  omega

theorem first (cfg : Layout m D c) (go : Play m D c h f a x cap ds)
    (one : ∀ i, f < i → i ≤ finish c a ds.length+1+latest m c cap+D → (h.input i).command ≠ 3) :
    ∃ t, Fell h t ∧ finish c a ds.length < t ∧
      (∀ i, f < i → i ≤ t → (h.state i).phase.busy) ∧
      Within D (finish c a ds.length+1+latest m c cap) (t + best m ds x*c.gap) := by
  obtain ⟨t,fall,range⟩ := (schedule cfg go).time
  have le := Nat.mul_le_mul_right c.gap (Nat.le_trans (progress m x ds).2 go.capacity)
  have := slack cfg cap
  refine ⟨t, fall, ?_, ?_, range⟩
  · have := range.1; omega
  intro i lo hi
  apply fall.priorBusy _ hi
  intro j l u
  exact one j (by omega) (by have := range.2; omega)

def Noisy (r trueTime seen : Nat) := trueTime ≤ seen+r ∧ seen ≤ trueTime+r

def read (s D r last base stop : Nat) := (base+last+D+2*r-stop)/s

variable {s r base stop last : Nat}

theorem recover (ok : D+4*r < s) (range : Within D (a+last) (t+x*s))
    (startError : Noisy r a base) (endError : Noisy r t stop) :
    read s D r last base stop = x := by
  unfold read
  unfold Within at range
  unfold Noisy at *
  apply Nat.div_eq_of_lt_le
  · omega
  rw [Nat.succ_mul x s]
  omega

theorem Answer.optimum (ans : Answer m D c h a x cap ds) (ok : D+4*r < c.gap) :
    ∃ t, Fell h t ∧ ∀ ref obs, Noisy r (finish c a ds.length+1) ref → Noisy r t obs →
      let score := read c.gap D r (latest m c cap) ref obs
      Can m x ds score ∧ ∀ z, Can m x ds z → z ≤ score := by
  obtain ⟨t,fall,range⟩ := ans.time
  refine ⟨t,fall,?_⟩
  intro ref obs startError endError
  dsimp only
  rw [recover ok range startError endError]
  exact ⟨attains _ _ _, fun _ h => h.optimal⟩

/-- At equality, progress zero and one permit precisely the same pair
of timestamps. This is ambiguity in the time model alone. -/
theorem alias (bound : s = D+4*r) (large : s ≤ last) (a : Nat) :
    ∃ a' t t' b e, Within D (a+last) (t+0*s) ∧ Within D (a'+last) (t'+1*s) ∧
      Noisy r a b ∧ Noisy r a' b ∧ Noisy r t e ∧ Noisy r t' e := by
  refine ⟨a+2*r,a+last,a+last-2*r,a+r,a+last-r,?_⟩
  simp only [Within,Noisy,Nat.zero_mul,Nat.one_mul]
  omega

end Pinwheel.Collective.Booking
