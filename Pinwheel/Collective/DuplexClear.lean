import Pinwheel.Collective.DuplexGaps

/-! Private readout leaves regular gaps for an independent measurement on the same bus. -/
namespace Pinwheel.Collective.Duplex

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (relay detector Letter out sense slot Board Group Counter plus reserve fixed bus)

variable {ι : Type} {a t n j : Nat} {b : Board a ι} {g : Group ι} {i : ι}
  {s : States ι} {u : Action ι} {r d : Counter ι} {w v : List (Action ι)}

open SelfClock (raw)
open Inhibit (out_pin endTX Dates Prepared fetched)

structure Clear (b : Board a ι) (g : Group ι) (t n : Nat) : Prop where
  stopR : ∀ i ∈ g, (b.r i).image.fetch 1 = some .halt
  stopD : ∀ i ∈ g, (b.d i).image.fetch 1 = some .halt
  /-- From the end of the blank through the last release, S is high, B arbitrary,
  and the TX releases Y. Its detector is still connected. -/
  highY : ∀ i ∈ g, ∀ j, t ≤ j → j < endTX t n →
    ((b.r i).run.input j).rawInputs = raw (!out (b.d i).run j) true ∧
    ∃ y, ((b.d i).run.input j).rawInputs = raw (!out (b.d i).run j) y
  lowY : ∀ i ∈ g, ∀ j, endTX t n ≤ j → j ≤ endTX t n+n*12 →
    ((b.d i).run.input j).rawInputs = raw false false

theorem Clear.silent (z : Clear b g t n)
    (ready : Ready b g t initial r d) (i : ι) (key : i ∈ g) (lo : t ≤ j) (hi : j ≤ endTX t n) :
    On detector (b.d i).run j idle (d i) := by
  induction lo
  · exact ready.detectors i key
  · rename_i k lo ih
    have a := ih (by omega)
    apply a.stay (by simp [idle])
    right
    unfold Profile.matchAt
    obtain ⟨y,pins⟩ := (z.highY i key k lo hi).2
    rw [pins,Inhibit.low,out_pin a.now]
    cases y <;> rfl

theorem Clear.enabled (z : Clear b g t n)
    (ready : Ready b g t initial r d) (i : ι) (key : i ∈ g) (j : Nat) (lo : t ≤ j)
    (e : j < endTX t n) : relay.matchAt (b.r i).run j = true := by
  unfold Profile.matchAt
  rw [(z.highY i key j lo e).1,Inhibit.high,out_pin (z.silent ready i key lo (Nat.le_of_lt e)).now]
  rfl

theorem Clear.readR (z : Clear b g t n)
    (ready : Ready b g t initial (reserve n r) d) (i : ι) (key : i ∈ g) :
    fetched (b.r i) (t+(n-r i)*4+4) := by
  apply Sink.read (ready.relays i key) rfl _ (z.stopR i key)
  intro j lo hi
  change j ≤ t+(n-r i)*4 at hi
  exact z.enabled ready i key j lo (by unfold endTX; omega)

theorem Clear.readD (z : Clear b g t n)
    (ready : Ready b g t initial r (reserve n d)) (i : ι) (key : i ∈ g) :
    fetched (b.d i) (endTX t n+(n-d i)*12+4) := by
  have e : t ≤ endTX t n := by unfold endTX; omega
  apply Sink.read (z.silent ready i key e (Nat.le_refl _)) rfl _ (z.stopD i key)
  intro j lo hi
  change j ≤ endTX t n+(n-d i)*12 at hi
  unfold Profile.matchAt
  rw [z.lowY i key j lo (by omega)]
  rfl

structure Still (b : Board a ι) (g : Group ι) (t n : Nat) : Prop where
  release : ∀ i ∈ g, (b.r i).image.idle = {}
  no : ∀ i ∈ g, ∀ j, t ≤ j → j < t+n*4+2 → ((b.r i).run.input j).command ≠ 3

theorem Clear.gap (z : Clear b g t n) (keep : Still b g t n)
    (ready : Ready b g t initial (reserve n r) d) (k : Nat) (le : k ≤ n) :
    bus b g (t+2+k*4) = false := by
  simp only [bus,List.any_eq_false]
  intro i key
  rw [Bool.not_eq_true]
  apply gaps (j:=t+2+k*4) (n:=n-r i) (k:=k) (on:=ready.relays i key) rfl _ (z.stopR i key)
    (keep.release i key) (.inl (by omega)) (fun j lo hi => keep.no i key j lo (by omega))
  intro j hi
  exact z.enabled ready i key _ (by omega) (by unfold endTX; omega)

theorem program (z : Given b g t w) (drainAt : Clear b g (stop t w.length) w.length) :
    let x := play g initial w
    watch b g initial t (close w) ∧ observed b g t (w.length+1) = x.words++[empty] ∧
    Dates b g (stop t w.length) w.length x.relayHits x.detectorHits := by
  obtain ⟨go,seen,ans⟩ := z.run
  exact ⟨seen,ans,drainAt.readR go,drainAt.readD go⟩

end Pinwheel.Collective.Duplex
