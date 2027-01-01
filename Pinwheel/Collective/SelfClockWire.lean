import Pinwheel.Collective.SelfClockFind
import Pinwheel.Collective.SinkDrain

/-! A frame as raw tests with immediate feedback. -/
namespace Pinwheel.Collective.SelfClock

open Program.StreamingReady Pipeline Cycle Sink

variable {K W i j a b n r t s f k x y z : Nat} {d : Profile}
  {p : Program} {h : Execution a p} {u v q : Option Nat} {c : Frame} {w l : List Frame}

def phase (d : Profile) (W : Nat) : Option Nat → Cursor
  | none => idle
  | some i => arc d (i*W)

def sink (ps : Pins) := ps.enabled.getLsbD 0

structure Wire (K W : Nat) (d : Profile) (h : Execution a p) (f : Nat) (c : Frame) : Prop where
  width : 2 ≤ W
  size : K*W = d.stride
  read : ∀ i, i < K →
    d.matchAt h (f+i*W) = (c.gate i && (c.drive i || sink (h.state (f+i*W)).pins))
  block : ∀ i, i < K → ∀ j, f+i*W < j → j < f+(i+1)*W → d.matchAt h j = false

def End (d : Profile) (h : Execution a p) (f W : Nat) (q : Option Nat) (n : Nat) :=
  On d h (f+d.stride) (phase d W q) (n+skip q)

variable {g : Cursor}

theorem Wire.room (u : Wire K W d h f c) (hi : i < K) :
    i*W + 2 ≤ d.stride := by
  have H := Nat.mul_le_mul_right W hi
  rw [Nat.succ_mul,u.size] at H
  have := u.width
  omega

theorem Wire.fire (u : Wire K W d h f c) (hi : i < K) (credit : 0 < n)
    (on : On d h (f+i*W) g (n+1)) (ready : g.due = 0) (hit : d.matchAt h (f+i*W)) :
    End d h f W (some i) n := by
  have r := u.room hi
  have stop := on.later hit ready (i:=d.stride-i*W) (by omega) (by omega) (.inl credit)
  rw [show f+i*W+(d.stride-i*W) = f+d.stride by omega,
    show d.stride-(d.stride-i*W)=i*W by omega] at stop
  exact stop

theorem Wire.idleRead (u : Wire K W d h f c) (hi : i < K)
    (on : On d h (f+i*W) idle n) : d.matchAt h (f+i*W) = forced c i := by
  rw [u.read i hi, on.now]
  simp [forced,idle,pin,sink]

theorem Wire.own (u : Wire K W d h f c) (hi : i < K)
    (on : On d h (f+i*W) (arc d 0) n) : d.matchAt h (f+i*W) = c.gate i := by
  rw [u.read i hi,on.now]
  simp [arc,Profile.releases,pin,sink,held]

theorem Wire.clear (u : Wire K W d h f c) (hi : i < K)
    (on : On d h (f+i*W) idle n) (no : forced c i = false) :
    On d h (f+(i+1)*W) idle n := by
  apply linger on (by rw [Nat.succ_mul]; omega)
  intro j lo endAt
  rcases Nat.eq_or_lt_of_le lo with eq|lt
  · subst j
    exact (u.idleRead hi on).trans no
  · exact u.block i hi _ lt endAt

theorem Wire.shut (u : Wire K W d h f c) (hi : i < K)
    (on : On d h (f+i*W) (arc d 0) n) (no : c.gate i = false) :
    On d h (f+(i+1)*W) idle n := by
  have w := u.width
  have u₁ := u.block i hi (f+i*W+1) (by omega) (by rw [Nat.succ_mul]; omega)
  have a := on.fade ((u.own hi on).trans no) u₁
  apply linger a (by rw [Nat.succ_mul]; omega)
  exact fun j lo endAt => u.block i hi j (by omega) endAt

end Pinwheel.Collective.SelfClock
