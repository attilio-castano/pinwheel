import Pinwheel.Collective.SelfClockApply
import Pinwheel.Collective.SelfClockCompile

/-! One common date recovers the final phase and number of misses. -/
namespace Pinwheel.Collective.SelfClock

open Program.StreamingReady Pipeline Cycle Sink

variable {K W i j a b n r t s f k x y z : Nat} {d : Profile}
  {p : Program} {h : Execution a p} {u v q : Option Nat} {c : Frame} {w l : List Frame}

def origin (d : Profile) (w : List Frame) (f : Nat) :=
  f + d.stride + w.length*d.stride

def date (d : Profile) (w : List Frame) (f W j r : Nat) :=
  origin d w f + j*W + r*d.stride + d.hi.val + 4

def readback (d : Profile) (w : List Frame) (f W t : Nat) :=
  let offset := t - (origin d w f + d.hi.val + 4)
  (offset % d.stride / W, offset / d.stride)

def Reply (h : Execution a p) (t : Nat) :=
  (h.state t).phase.busy ∧ (h.state (t+1)).phase = .completed

theorem Wire.load (line : Wire K W d h f (fill i)) (hi : i < K)
    (pos : 0 < n) (on : On d h f idle (n+1)) :
    On d h (f+d.stride) (arc d (i*W)) n := by
  have a := line.search (i:=0) pos (Nat.zero_le _) (by simpa using on)
  rw [fill_hit hi] at a
  exact a

theorem Wire.unload (line : Wire K W d h f c) (hj : j < K)
    (on : On d h (origin d w f) (arc d (j*W)) (1+r))
    (serve : ∀ i, origin d w f ≤ i → i < origin d w f + (r+1)*d.stride →
      d.matchAt h i = true)
    (halt : p.fetch 1 = some .halt) :
    Reply h (date d w f W j r) := by
  have s := on.coast (i:=j*W) (Nat.le_refl _) (.inl (by omega))
  rw [Nat.sub_self, Nat.add_comm 1] at s
  apply Sink.read s rfl _ halt
  intro i lo hi
  have := line.room hj
  apply serve i (by omega)
  rw [Nat.succ_mul]
  omega

theorem Maps.reply (m : Maps K w i j r)
    (bus : Bus K W d h f (fill i :: w)) (hi : i < K) (hj : j < K)
    (on : On d h f idle (w.length+2))
    (serve : ∀ u, origin d w f ≤ u → u < origin d w f + (r+1)*d.stride →
      d.matchAt h u = true)
    (halt : p.fetch 1 = some .halt) :
    Reply h (date d w f W j r) := by
  obtain ⟨line,rest⟩ := bus
  have a := line.load hi (n:=1+w.length) (by omega) (by rwa [Nat.add_comm 1])
  exact line.unload hj (m.realize rest (by decide : 0 < 1) hi a) serve halt

theorem decode (size : K*W = d.stride) (width : 0 < W) (hj : j < K) :
    readback d w f W (date d w f W j r) = (j,r) := by
  have b := Nat.mul_lt_mul_of_pos_right hj width
  rw [size] at b
  have e : date d w f W j r - (origin d w f + d.hi.val + 4) = j*W + r*d.stride := by
    unfold date
    omega
  simp only [readback,e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b,
    Nat.mul_div_cancel j width,Nat.add_mul_div_right _ _ (by omega : 0 < d.stride),
    Nat.div_eq_of_lt b,Nat.zero_add]

theorem Problem.program {xs : List Nat} {g : Nat → Nat} (task : Problem K xs g) :
    ∃ w : List Frame, w.length + scratch xs ≤ 2*xs.length ∧
    ∀ i ∈ xs, ∀ {a : Nat} {p : Program} {h : Execution a p} {d f W},
      Bus K W d h f (fill i :: w) → On d h f idle (w.length+2) →
      (∀ u, origin d w f ≤ u → u < origin d w f + (fee i (g i)+1)*d.stride →
        d.matchAt h u = true) →
      p.fetch 1 = some .halt →
      ∃ t, Reply h t ∧ readback d w f W t = (g i, fee i (g i)) := by
  obtain ⟨word,s⟩ := task.compile
  refine ⟨word,s.budget,?_⟩
  intro i hi a p h d f W bus on serve halt
  have hj := (task.target i hi).2
  have ok := (s.active i hi).reply bus (task.index i hi) hj on serve halt
  obtain ⟨line,_⟩ := bus
  exact ⟨_,ok,decode line.size (Nat.lt_of_succ_lt line.width) hj⟩

end Pinwheel.Collective.SelfClock
