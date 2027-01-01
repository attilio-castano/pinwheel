import Pinwheel.Collective.DuplexMeter

/-! Overlay a policy address on the same public wire during the private balances' drain. -/
namespace Pinwheel.Collective.Duplex

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (relay detector Letter out sense slot Board Group Counter plus reserve fixed bus)

variable {ι : Type} {a t n j : Nat} {b : Board a ι} {g : Group ι} {i : ι}
  {s : States ι} {u : Action ι} {r d : Counter ι} {w v : List (Action ι)}
  {p : Program} {h : Execution a p} {mask : Nat → Pair} {xs : List Pair}

open Cadence (Edge)
open Histogram (Silent)

def stamp (t n m : Nat) := stop t n+6+m*4

structure CounterAt (b : Board a ι) (g : Group ι) (h : Execution a p)
    (mask : Nat → Pair) (t : Nat) (w : List (Action ι)) : Prop where
  start : ∃ f, Meter.Start relay h f (w.length+1) ∧ f+2 ≤ t ∧
    ∀ j, f+2 ≤ j → j < t → relay.matchAt h j = false
  observe : taps b g h mask t w
  drain : ∀ k ≤ w.length, let j := stop t w.length+2+k*4
    (h.input j).rawInputs = SelfClock.raw (!bus b g j) true

theorem dotted (go : relay.Live h t 0 (n+1)) (row : p.fetch 1 = some .halt)
    (hits : Dots h t n) : Edge h (t+2) (t+4+n*4) := by
  induction n generalizing t
  · have e := Cadence.final go (hits 0 (Nat.zero_le _)) (Cadence.haltTail row)
    change Edge h (t+2) (t+4) at e
    exact e
  rename_i n ih
  have start : Match h relay.guard t t :=
    ⟨Nat.le_refl _,hits 0 (Nat.zero_le _),fun _ _ _ => by omega⟩
  have step := go.next (by omega) start
  have next := ih step (fun i le => by
    rw [show t+relay.stride+i*4 = t+(i+1)*4 by change t+4+i*4 = _; omega]
    exact hits (i+1) (Nat.succ_le_succ le))
  rw [show t+4+(n+1)*4 = t+relay.stride+4+n*4 by change _ = t+4+4+n*4; omega]
  refine ⟨next.stop,Silent.join ?_ next.before,next.rest⟩
  intro i lo hi
  rw [Histogram.marker,go.output (by omega) start _ lo hi]
  split <;> simp [held]

theorem CounterAt.edge (conf : CounterAt b g h mask t w) (z : Given b g t w)
    (clear : Clear b g (stop t w.length) w.length)
    (still : Still b g (stop t w.length) w.length) :
    let m := total mask t (play g initial w).words
    m ≤ w.length ∧ Edge h (t+2) (stamp t w.length m) := by
  obtain ⟨f,cfg,lead,pre⟩ := conf.start
  obtain ⟨ready,seen,_⟩ := z.run
  have d := meter_sum mask t (play g initial w).words
  rw [size] at d
  have on : relay.Live h t 0 (w.length+1) := cfg.atData (Nat.succ_pos _) lead pre
  rw [←d.1,Nat.add_assoc] at on
  obtain ⟨go,silent⟩ := Meter.consume (Nat.succ_pos _) (samples conf.observe seen) on
  change relay.Live h _ (act 4 _ _) _ at go
  rw [d.2.1,d.2.2,←Nat.add_assoc] at go
  rw [d.2.2,←Nat.add_assoc] at silent
  have terms : Dots h (stop t w.length+2) (total mask t (play g initial w).words) := by
    intro k le
    have bound : k ≤ w.length := by omega
    have pin := conf.drain k bound
    rw [Profile.matchAt,pin,Inhibit.high,clear.gap still ready k bound]
    rfl
  have done := dotted go cfg.halt terms
  exact ⟨by omega,done.stop,Silent.join silent done.before,done.rest⟩

end Pinwheel.Collective.Duplex
