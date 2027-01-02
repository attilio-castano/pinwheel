import Pinwheel.Collective.DuplexPacket
import Pinwheel.Collective.FlowDateDrain
import Pinwheel.Collective.InhibitClear

/-! Any split program may publish the final detector date without a host read. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}
open Cycle Sink
open Inhibit (detector relay)
variable {x : Profile} {y : Cursor}
open Inhibit (Board Group out out_pin reserve endTX)
open SelfClock (raw)
variable {ι : Type} {board : Board a ι} {who : Group ι} {k : ι}
  {w : List (Duplex.Action ι)}

structure Expose (h : Execution a p) (s t n : Nat) : Prop where
  wait : Dark h s t
  active : Drives h 2 t (t+n)
  busy : (h.state (t+n-1)).phase.busy
  after : Rest (h.state (t+n))

def base (t n : Nat) := endTX (Duplex.stop t n) n

structure Finish (h : Execution a p) (s t n : Nat) : Prop where
  released : ∀ i, s ≤ i → i < t →
    ∃ y, (h.input i).rawInputs = raw (!out h i) y
  low : ∀ i, t ≤ i → i ≤ t+n*12 → (h.input i).rawInputs = raw false false

theorem Finish.wait (v : Finish h s t n) (g : On detector h s idle j) (le : s ≤ t) :
    On detector h t idle j := by
  suffices e : ∀ i, s ≤ i → i ≤ t → On detector h i idle j from e t le (Nat.le_refl _)
  intro i lo
  induction lo
  · exact fun _ => g
  rename_i i l ih
  intro e
  have b := ih (by omega)
  apply b.stay (by simp [idle])
  right
  obtain ⟨y,q⟩ := v.released _ l e
  rw [Profile.matchAt,q,Inhibit.low,out_pin b.now]
  cases y <;> rfl

theorem Finish.emit (v : Finish h s t n) (g : On detector h s idle (n-j+1))
    (le : s ≤ t) (row : Tail p 2 r) :
    Expose h t (t+(n-j)*12+5) (r.val+4) := by
  have x := v.wait g le
  have all : ∀ i ≤ n-j, detector.matchAt h (t+i*detector.stride) := by
    intro i m
    change detector.matchAt h (t+i*12)
    rw [Profile.matchAt,v.low _ (by omega) (by omega)]; rfl
  have y : EndAt h t (t+(n-j)*12+4) := drain x rfl rfl all
  obtain ⟨a,b,c⟩ := signal y.1 row.row row.halt row.idle
  refine ⟨y.2,a,?_,c⟩
  rwa [show t+(n-j)*12+5+(r.val+4)-1=t+(n-j)*12+4+(r.val+4) by omega]

theorem publish (ok : Duplex.Given board who t w) (idx : k ∈ who)
    (endgame : Finish (board.d k).run (Duplex.stop t w.length) (base t w.length) w.length)
    (row : Tail (board.d k).image 2 r) :
    let s := base t w.length
    let bill := (Duplex.play who Duplex.initial w).detectorHits k
    Expose (board.d k).run s (s+(w.length-bill)*12+5) (r.val+4) := by
  exact endgame.emit (ok.run.1.detectors _ idx) (by unfold base endTX; omega) row

theorem Expose.observe (e : Expose h s t n) (idle : p.idle = {})
    (no : ∀ j ≥ t+n, (h.input j).command ≠ 3) (le : s ≤ i) :
    (h.state i).pins.enabled[1] = true ↔ t ≤ i ∧ i < t+n := by
  by_cases y : i < t
  · rw [e.wait i le y]; simp [Nat.not_le.mpr y]
  by_cases w : i < t+n
  · rw [e.active i (by omega) w]
    simp [Signal.active,Nat.le_of_not_lt y,w]
  rw [silent e.after idle no (by omega)]
  simp [w]

end Pinwheel.Collective.Flow.Signal
