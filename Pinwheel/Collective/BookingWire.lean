import Pinwheel.Collective.BookingClock

/-! Sufficient wiring conditions for a date. Each transmitter
has a released boundary of r guard ticks. The separate taps may
choose different delays afresh at every raw sample. -/
namespace Pinwheel.Collective.Booking

open Cycle

def joint (rows : Fin n → Day) : Day := fun i => decide (∀ k, rows k i)

def wires (v : Fin n → Nat → Bool) (lag : Fin n → Nat → Nat) (t : Nat) :=
  decide (∀ k, v k (t-lag k t))

def center (m : Nat) (c : Profile) (a i : Nat) := stamp c a (slot m (2*i))

/-- The symbol centered at w runs from w−s+r up to w+s,
then releases the wire for r ticks. -/
structure Symbol (s r w : Nat) (bit : Bool) (v : Nat → Bool) : Prop where
  value : ∀ t, w+r ≤ t+s → t < w+s → v t = bit
  openEnd : ∀ t, w+s ≤ t → t < w+s+r → v t

def Sends (m r : Nat) (c : Profile) (a : Nat) (d : Day) (v : Nat → Bool) :=
  ∀ i, i < m → Symbol c.gap r (center m c a i) (d i) v

def Taps (D : Nat) (lag : Fin n → Nat → Nat) := ∀ k t, lag k t ≤ D

variable {m D r s n a t j i w : Nat} {c : Profile}
variable {v : Fin n → Nat → Bool} {lag : Fin n → Nat → Nat} {rows : Fin n → Day}

theorem meet (send : ∀ k, Sends m r c a (rows k) (v k)) (delay : Taps D lag)
    (margin : r+D ≤ c.gap) (hi : i < m) (lo : center m c a i ≤ t)
    (endAt : t < center m c a i + c.gap) : wires v lag t = joint rows i := by
  have same : ∀ k, v k (t-lag k t) = rows k i := by
    intro k
    have := delay k t
    exact (send k i hi).value _ (by omega) (by omega)
  simp [wires, joint, same]

theorem released (send : ∀ k, Sends m r c a (rows k) (v k)) (delay : Taps D lag)
    (room : D < r) (hi : i < m) : wires v lag (center m c a i + c.gap + D) := by
  apply decide_eq_true
  intro k
  have := delay k (center m c a i + c.gap + D)
  exact (send k i hi).openEnd _ (by omega) (by omega)

theorem odd (lt : j < width m) (parity : j%2 = 1) (c : Profile) (a) :
    j/2+1 < m ∧ stamp c a (slot m j) = center m c a (j/2+1) + c.gap := by
  unfold width at lt
  constructor
  · omega
  unfold center
  rw [← stamp_succ]
  congr 1
  unfold slot width
  omega

theorem onWire (cfg : Layout m D c) (send : ∀ k, Sends m r c a (rows k) (v k))
    (delay : Taps D lag) (margin : r+D ≤ c.gap) (room : D < r) :
    Line m D c (wires v lag) a (joint rows) := by
  have interior := cfg.room
  have atEnd : center m c a 0 + c.gap = a+duration c := by
    simp [center,stamp,slot,duration,← cfg.stride,Nat.add_assoc]
  constructor
  · intro j lt yes
    by_cases wait : j%2 = 1
    · obtain ⟨hi,eq⟩ := odd lt wait c a; rw [eq]; exact released send delay room hi
    have hi : j/2 < m := by unfold width at lt; omega
    have eq : stamp c a (slot m j) = center m c a (j/2) := by unfold center; rw [show 2*(j/2) = j by omega]
    rw [eq,meet send delay margin hi (by omega) (by omega)]
    simpa [enabled,wait] using yes
  · intro j lt no t lo hi
    have parity : j%2 ≠ 1 := by intro wait; simp [enabled,wait] at no
    have fit : j/2 < m := by unfold width at lt; omega
    have eq : stamp c a (slot m j) = center m c a (j/2) := by unfold center; rw [show 2*(j/2) = j by omega]
    rw [eq] at lo
    rw [stamp_succ,eq] at hi
    rw [meet send delay margin fit lo hi]
    simpa [enabled, parity] using no
  · intro j lt no
    have parity : j%2 ≠ 1 := by intro wait; simp [enabled,wait] at no
    have fit : j/2 < m := by unfold width at lt; omega
    have eq : stamp c a (slot m j) = center m c a (j/2) := by unfold center; rw [show 2*(j/2) = j by omega]
    rw [stamp_succ,eq]
    exact released send delay room fit
  rw [← atEnd]
  exact released send delay room (by have := cfg.many; omega)

open Program.StreamingReady Pipeline

def AllSent (m r : Nat) (c : Profile) (a : Nat) (ds : List (Fin n → Day))
    (v : Fin n → Nat → Bool) :=
  ∀ j, ∀ hj : j < ds.length, ∀ k, Sends m r c (finish c a j) (ds[j] k) (v k)

private theorem high : ∀ x : BitVec 2, ((x &&& 1#2) == 1#2) = x[0] := by
  decide +kernel

theorem wired {b : Nat} {p : Program} {h : Execution b p} {ds : List (Fin n → Day)}
    (cfg : Layout m D c) (mask : c.mask = 1) (value : c.value = 1)
    (send : AllSent m r c a ds v) (delay : Taps D lag)
    (margin : r+D ≤ c.gap) (room : D < r)
    (pin : ∀ t, (h.input t).rawInputs[0] = wires v lag t) :
    Dates m D c (c.matchAt h) a (ds.map joint) := by
  have matchX : c.matchAt h = wires v lag := by
    funext t
    simp [Profile.matchAt, Profile.guard, Guard.matches, mask, value, high, pin]
  rw [matchX]
  induction ds generalizing a
  · exact True.intro
  rename_i d ds ih
  constructor
  · apply onWire cfg _ delay margin room
    have first := send 0 (by simp)
    rw [List.getElem_cons_zero] at first
    simpa [finish] using first
  apply ih
  intro j hj k
  have ok := send (j+1) (by simpa using hj) k
  have eq : finish c a (j+1) = finish c (a+duration c) j := by
    unfold finish; rw [Nat.succ_mul]; omega
  simpa [eq] using ok

end Pinwheel.Collective.Booking
