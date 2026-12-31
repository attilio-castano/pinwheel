import Pinwheel.Collective.MirrorListen

/-! Each sender only needs the selected rank. Add earlier
counters if every award should be visible at the host. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}
variable {b : Bid} {u₁ : Hall.Job} {bit full : Bool}
variable {src : Taps} {ports : Nat → Chip bus}

def meter (ports : Nat → Chip bus) (t n c j : Nat) :=
  j < n ∧ ∃ q, q < c ∧ Alarm (ports q).run t j

def index (bit : Bool) (c : Nat) := if bit then c else c-1

def Bank (ports : Nat → Chip bus) (src : Taps) (b : Bid)
    (t m : Nat) (bit full : Bool) :=
  ∀ q, q = index bit b.cap ∨ (full ∧ q < b.cap) →
    Filter copy (ports q).run src b t m q

theorem Bank.read (link : Bank ports src b t m bit true) (data : Transport src t m z)
    (tail : Tail n d z) (want : Tail n 0 b.wants) (room : endRow z n d + b.cap < m) :
    meter ports t n b.cap = clip n (b.win z) := by
  funext j
  apply propext
  refine ⟨?_,?_⟩
  · rintro ⟨lt,q,le,seen⟩
    obtain ⟨i,stop⟩ := detected tail want room (Nat.le_of_lt le)
    have run := ((link q (.inr ⟨rfl,le⟩)).wire rfl data).run
    obtain rfl := uniqueAlarm seen (run.time stop)
    exact ⟨lt,stop.2.1,by have := stop.2.2; omega⟩
  rintro ⟨lt,on,le⟩
  have run := ((link _ (.inr ⟨rfl,le⟩)).wire rfl data).run
  unfold endRow at room
  exact ⟨lt,_,le,run.time ⟨by omega,on,rfl⟩⟩

theorem Bank.select (link : Bank ports src b t m bit full) (data : Transport src t m z)
    (tail : Tail n d z) (want : Tail n 0 b.wants) (room : endRow z n d + b.cap < m)
    (pos : 0 < b.cap) : ∃ j,
      Found (b.ask z) m (Hall.rank bit b.cap) j ∧
      Alarm (ports (index bit b.cap)).run t j ∧
      ∀ v lag, Level (quietPin (ports (index bit b.cap)).run v lag) t (fun i => j < i) := by
  have le : index bit b.cap ≤ b.cap := by unfold index; split <;> omega
  obtain ⟨j,stop⟩ := detected tail want room le
  obtain ⟨x,go,line⟩ := (link _ (.inl rfl)).wire rfl data
  have eq : Hall.rank bit b.cap = index bit b.cap + 1 := by
    unfold Hall.rank index
    split <;> omega
  rw [eq]
  exact ⟨_,stop,(go.run line).time stop,outputLevel go line stop copy_open⟩

end Pinwheel.Collective.Mirror
