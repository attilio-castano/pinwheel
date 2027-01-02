import Pinwheel.Collective.SingleBusPins

/-! Every prefix of the feedback circuit, including pre-START clocks.
The certificate checks the expected traces on isolated chips, then
closes the 42 connections at once. No drives or dates in the circuit. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady

def command (x : Address) (i : Port) (t : Nat) : Input :=
  { command := if t = 90 then 3 else 0, expectedGeneration := 1,
    startCount := .ofNat 16 (count x i) }

def circuit (f : Table) (x : Address) (b : Board) : Replay.Board Port where
  image := chip f
  initial _ := {generation := 1}
  host := command x
  connect := resolve b
  causal := causal b

def claim (f : Table) (x : Address) (b : Board) (i : Port) (t : Nat) (s : State 1) :=
  (t ≤ 90 → s.phase = .free) ∧
  (90 < t → s.phase.busy = decide (t ≤ stop x b i)) ∧
  (stop x b i < t → s.phase = .completed ∧ Sensor.Holds s (saved f x b i))

def prediction (f : Table) (x : Address) (b : Board) : Replay.Trace Port where
  raw i t := levels (line b (intent f x b) i t)
  pins := pins f x b
  test := claim f x b

variable (f : Table) (x : Address) (b : Board) (i : Port) (t : Nat)

theorem runtime : (command x i t).Runtime ∧ (command x i t).command ≠ 4 := by
  by_cases e : t = 90 <;> simp [command,Program.Streaming.Input.Runtime,e]

def device : Sensor.Device 1 (chip f i) where
  input u := {command x i u with rawInputs := (prediction f x b).raw i u}
  state := (circuit f x b).replay (prediction f x b) i
  runtime u := (runtime x i u).1
  transition _ := rfl
  quiet _ := rfl
  retain u := (runtime x i u).2

theorem prepared (early : t ≤ 90) :
    let s := (device f x b i).state t
    s.phase = .free ∧ s.pins = {} ∧ s.generation = 1 ∧ s.transfer = 0 := by
  let h := device f x b i
  have cmd : ∀ v, (h.input v).command = if v=90 then 3 else 0 := fun _ => rfl
  change (h.state t).phase = .free ∧ (h.state t).pins = {} ∧ (h.state t).generation = 1 ∧
    (h.state t).transfer = 0
  induction t
  · exact ⟨rfl,rfl,rfl,rfl⟩
  rename_i t ih
  obtain ⟨ph,pads,g,tr⟩ := ih (by omega)
  rw [h.transition]
  simp [step,(h.runtime _).1,cmd,show t ≠ 90 by omega,clock,engine,ph,pads,g,tr]

theorem matchesBus : Given (device f x b i) f x b i := by
  refine ⟨⟨⟨Nat.zero_lt_succ 31,fun _ => rfl⟩,⟨rfl,?_,?_⟩,
    fun u hu => (prepared f x b i u hu).2.1,rfl,fun e => row f i e⟩,?_⟩
  · change (BitVec.ofNat 16 (count x i)).toNat = count x i
    have := sizes x i
    simp only [BitVec.toNat_ofNat]
    omega
  · obtain ⟨ph,_,g,tr⟩ := prepared f x b i 90 (by decide)
    simp only [State.canStart,ph,g,tr]
    rfl
  intro t
  exact (by decide +kernel : ∀ v : Bool, (levels v)[0] = v) _

theorem solve (k : Nat) : (circuit f x b).Certified (prediction f x b) k := by
  apply Replay.Board.certify
  · intro i u
    have ok := (matchesBus f x b i).result
    refine ⟨ok.pins u,fun e => (prepared f x b i u e).1,?_,ok.done _⟩
    exact ok.busy (h:=device f x b i)
      (fun v hv => show (if v = 90 then 3 else 0 : BitVec 4) = 0 from if_neg (by omega)) u
  exact fun i t => sampled f x b i t

theorem silent (past : stop x b i < t) : pins f x b i t = {} := by
  unfold pins intent
  unfold stop at past
  split
  · rename_i e
    rw [if_pos e] at past
    rw [pulse,decide_eq_false (by omega)]
    rfl
  rename_i e
  rw [if_neg e] at past
  split
  · rename_i m
    rw [if_pos m] at past
    rw [play,if_neg (by omega)]
    rfl
  rfl

theorem atRest {k s} (run : (circuit f x b).Run k s) (hi : t ≤ k) (past : stop x b i < t) :
    (s i t).phase = .completed ∧ (s i t).pins = {} ∧ Sensor.Holds (s i t) (saved f x b i) := by
  have obs := (solve f x b k).2.2 s run
  obtain ⟨done,data⟩ := (obs.2.2 i t hi).2.2 past
  exact ⟨done,(obs.1 i t hi).trans (silent f x b i t past),data⟩

theorem answer {k s} (run : (circuit f x b).Run k s) (hi : t ≤ k) (past : sample x b + 4 < t) :
    (s 6 t).phase = .completed ∧ (s 6 t).pins = {} ∧
    Sensor.Holds (s 6 t) (.queued [f (boardBit b x)]) := by
  exact atRest f x b 6 t run hi past

def Returns (v : Bool) :=
  (circuit f x b).Certified (prediction f x b) 2480 ∧
  ∀ s, (circuit f x b).Run 2480 s →
    (∀ i, (s i 2466).phase = .completed ∧ (s i 2466).pins = {}) ∧
    Sensor.Holds (s 6 1804) (.queued [v]) ∧
    resolve b (Replay.drives s) 6 (sample x b) = levels v

theorem returns : Returns f x b (f (boardBit b x)) := by
  have cert := solve f x b 2480
  refine ⟨cert,?_⟩
  intro s run
  have bound : sample x b + 4 ≤ 1803 := (reader_stop x b).1
  refine ⟨?_,(answer f x b 1804 run (by decide) (by omega)).2.2,?_⟩
  · intro i
    have done := atRest f x b i 2466 run (by decide) (Nat.lt_succ_of_le (deadline x b i))
    exact ⟨done.1,done.2.1⟩
  exact ((cert.2.2 _ run).2.1 6 _ (show sample x b ≤ 2480 by omega)).trans (congrArg levels (lookup f x b))

theorem correct (good : b.good) : Returns f x b (f x) := by
  simpa only [b.label x good] using returns f x b

theorem first_bad (late : b.lag 4 6 = 3) (early : b.path + b.lag 5 6 = 0) :
    Returns f x b (f (force x)) := by
  simpa only [boardBit,if_pos (b.phase.2.mpr ⟨late,early⟩)] using returns f x b

theorem only (v : Bool) : Returns f x b v ↔ v = f (boardBit b x) := by
  constructor
  · intro got
    obtain ⟨s,run⟩ := got.1.1
    have eq := (got.2 s run).2.2.symm.trans (((returns f x b).2 s run).2.2)
    exact (by decide +kernel : ∀ u w : Bool, levels u = levels w → u = w) _ _ eq
  rintro rfl
  exact returns f x b

theorem fails : ¬Returns f x b (f x) ↔
    b.lag 4 6 = 3 ∧ b.path + b.lag 5 6 = 0 ∧ f (force x) ≠ f x := by
  rw [only,← discrepancy x b f,selected,ne_eq,eq_comm]

end Pinwheel.Collective.SingleBus
