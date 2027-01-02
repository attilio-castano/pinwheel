import Pinwheel.Collective.SinkClock

/-! First and last ticks of a LOW pulse, including the terminal exception. -/
namespace Pinwheel.Collective.Sink

open Program.StreamingReady Pipeline Cycle

variable {a t n f i j k q m r v : Nat} {p : Program} {h : Execution a p} {d : Profile}
  {c : Cursor} {b : Bool}

def arc (d : Profile) (q : Nat) : Cursor :=
  ⟨q,d.releases (q+2),d.releases (q+1)⟩

def brief : Cursor := ⟨0,true,false⟩

def beginTick (d : Profile) (t : Nat) := t+d.hi.val+4

theorem move_arc (d : Profile) (q : Nat) :
    move d (arc d (q+1)) false = arc d q := by
  simp [move,arc,tick]

theorem On.coast (on : On d h t (arc d q) n)
    (a : i ≤ q) (safe : 0 < n ∨ d.lo.val+3 ≤ q-i) :
    On d h (t+i) (arc d (q-i)) n := by
  induction i
  · exact on
  · rename_i i ih
    have e : q-i = q-(i+1)+1 := by omega
    have prev := ih (by omega) (by omega)
    rw [e] at prev
    have next := prev.stay (by simp only [arc]; omega) (.inl (Nat.succ_ne_zero _))
    rwa [move_arc] at next

theorem On.rise (on : On d h t c (n+1))
    (yes : d.matchAt h t = true) (op : c.due = 0)
    (safe : 0 < n ∨ 0 < d.hi.val) :
    On d h (t+2) (arc d (d.stride-2)) n := by
  have a := on.fire yes op
  have e : (move d c true).due = d.stride-1 := by simp [move,tick,op]
  have s := a.stay (by rw [e]; unfold Profile.stride; omega)
    (.inl (by rw [e]; unfold Profile.stride; omega))
  suffices move d (move d c true) false = arc d (d.stride-2) by rwa [this] at s
  simp [move,tick,arc,op,Profile.stride,Profile.releases]
  omega

theorem On.later (on : On d h t c (n+1)) (yes : d.matchAt h t = true)
    (op : c.due = 0) (a : 2 ≤ i) (b : i ≤ d.stride)
    (safe : 0 < n ∨ d.lo.val+3 ≤ d.stride-i) :
    On d h (t+i) (arc d (d.stride-i)) n := by
  have u := on.rise yes op (by unfold Profile.stride at *; omega)
  have v := u.coast (i:=i-2) (by omega) (by omega)
  rwa [show t+2+(i-2) = t+i by omega, show d.stride-2-(i-2)=d.stride-i by omega] at v

theorem On.normal (on : On d h t c (n+1)) (yes : d.matchAt h t = true)
    (op : c.due = 0) (pos : 0 < n) :
    On d h (t+d.stride) (arc d 0) n ∧
    ∀ j, t+2 ≤ j → j < t+d.stride+2 →
      (h.state j).pins = pin (decide (beginTick d t ≤ j)) := by
  have a := on.later yes op (i:=d.stride) (by unfold Profile.stride; omega)
    (Nat.le_refl _) (.inl pos)
  rw [Nat.sub_self] at a
  refine ⟨a,?_⟩
  intro j lo hi
  by_cases eq : j = t+d.stride+1
  · subst j
    rw [a.soon]
    simp [arc,Profile.releases,beginTick,Profile.stride]
    congr 1
    symm
    exact decide_eq_true (by omega)
  have s := on.later yes op (i:=j-t) (by omega) (by omega) (.inl pos)
  rw [show t+(j-t)=j by omega] at s
  rw [s.now]
  congr 1
  by_cases le : beginTick d t ≤ j
  · rw [decide_eq_true le]
    simp [arc,Profile.releases,Profile.stride]
    unfold beginTick at le
    omega
  rw [decide_eq_false le]
  simp [arc,Profile.releases,Profile.stride]
  unfold beginTick at le
  omega

theorem On.fade (on : On d h t (arc d 0) n)
    (a : d.matchAt h t = false) (b : d.matchAt h (t+1) = false) :
    On d h (t+2) idle n := by
  have first := on.stay (by simp [arc]) (.inr a)
  have next := first.stay (by simp [move,tick,arc]) (.inr b)
  simpa [idle,move,tick,arc,Profile.releases] using next

end Pinwheel.Collective.Sink
