import Pinwheel.Collective.SingleBusPins

/-! Every prefix of the feedback circuit, including pre-START clocks.
The certificate checks the expected traces on isolated chips, then
closes the specified wiring. No drives or dates in the circuit. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady

def command (x : Address) (i : Port) (t : Nat) : Input :=
  { command := if t = 90 then 3 else 0, expectedGeneration := 1,
    startCount := .ofNat 16 (count x i) }

def circuit (f : Table) (x : Address) (b : Board) (q : Pitch) (w : Wiring) : Replay.Board Port where
  image i := chip f i q
  initial _ := {generation := 1}
  host := command x
  connect := resolve b w
  causal := causal b w

def claim (f : Table) (x : Address) (b : Board) (q : Pitch) (i : Port) (t : Nat) (s : State 1) :=
  (t ≤ 90 → s.phase = .free) ∧
  (90 < t → s.phase.busy = decide (t ≤ stop x b i q)) ∧
  (stop x b i q < t → s.phase = .completed ∧ Sensor.Holds s (saved f x b i q))

def prediction (f : Table) (x : Address) (b : Board) (q : Pitch) (w : Wiring) : Replay.Trace Port where
  raw := resolve b w (pins f x b q)
  pins := pins f x b q
  test := claim f x b q

variable (f : Table) (x : Address) (b : Board) (q : Pitch) (w : Wiring) (i : Port) (t : Nat)

theorem runtime : (command x i t).Runtime ∧ (command x i t).command ≠ 4 := by
  by_cases e : t = 90 <;> simp [command,Program.Streaming.Input.Runtime,e]

def device : Sensor.Device 1 (chip f i q) where
  input u := {command x i u with rawInputs := (prediction f x b q w).raw i u}
  state := (circuit f x b q w).replay (prediction f x b q w) i
  runtime u := (runtime x i u).1
  transition _ := rfl
  quiet _ := rfl
  retain u := (runtime x i u).2

theorem prepared (early : t ≤ 90) :
    let s := (device f x b q w i).state t
    s.phase = .free ∧ s.pins = {} ∧ s.generation = 1 ∧ s.transfer = 0 := by
  let h := device f x b q w i
  have cmd : ∀ v, (h.input v).command = if v=90 then 3 else 0 := fun _ => rfl
  change (h.state t).phase = .free ∧ (h.state t).pins = {} ∧ (h.state t).generation = 1 ∧
    (h.state t).transfer = 0
  induction t
  · exact ⟨rfl,rfl,rfl,rfl⟩
  rename_i t ih
  obtain ⟨ph,pads,g,tr⟩ := ih (by omega)
  rw [h.transition]
  simp [step,(h.runtime _).1,cmd,show t ≠ 90 by omega,clock,engine,ph,pads,g,tr]

theorem matchesBus : Given (device f x b q w i) f x b i q := by
  refine ⟨⟨⟨Nat.zero_lt_succ 31,fun _ => rfl⟩,⟨rfl,?_,?_⟩,
    fun u hu => (prepared f x b q w i u hu).2.1,rfl,fun e => row f i q e⟩,?_⟩
  · change (BitVec.ofNat 16 (count x i)).toNat = count x i
    have := sizes x i
    simp only [BitVec.toNat_ofNat]
    omega
  · obtain ⟨ph,_,g,tr⟩ := prepared f x b q w i 90 (by decide)
    simp only [State.canStart,ph,g,tr]
    rfl
  have raw : Sensor.raw (device f x b q w i) = observe w.front b (intent f x b q) i := by
    funext t
    exact primary f x b q w i t
  rw [raw]
  exact preserved f x b q w.front i w.keep

theorem solve (k : Nat) : (circuit f x b q w).Certified (prediction f x b q w) k := by
  apply Replay.Board.certify
  · intro i u
    have ok := (matchesBus f x b q w i).result
    refine ⟨ok.pins u,fun e => (prepared f x b q w i u e).1,?_,ok.done _⟩
    exact ok.busy (h:=device f x b q w i)
      (fun v hv => show (if v = 90 then 3 else 0 : BitVec 4) = 0 from if_neg (by omega)) u
  exact fun _ _ => rfl

theorem silent (past : stop x b i q < t) : pins f x b q i t = {} := by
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

theorem atRest {k s} (run : (circuit f x b q w).Run k s) (hi : t ≤ k) (past : stop x b i q < t) :
    (s i t).phase = .completed ∧ (s i t).pins = {} ∧ Sensor.Holds (s i t) (saved f x b i q) := by
  have obs := (solve f x b q w k).2.2 s run
  obtain ⟨done,data⟩ := (obs.2.2 i t hi).2.2 past
  exact ⟨done,(obs.1 i t hi).trans (silent f x b q i t past),data⟩

theorem answer {k s} (run : (circuit f x b q w).Run k s) (hi : t ≤ k) (past : sample x b q + 4 < t) :
    (s 6 t).phase = .completed ∧ (s 6 t).pins = {} ∧
    Sensor.Holds (s 6 t) (.queued [f (boardBit b x q)]) := by
  exact atRest f x b q w 6 t run hi past

def Returns (v : Bool) (q : Pitch := .plain) (w : Wiring := one) :=
  (circuit f x b q w).Certified (prediction f x b q w) q.release ∧
  ∀ s, (circuit f x b q w).Run q.release s →
    (∀ i, (s i q.doneBy).phase = .completed ∧ (s i q.doneBy).pins = {}) ∧
    Sensor.Holds (s 6 q.rxBy) (.queued [v]) ∧
    resolve b w (Replay.drives s) 6 (sample x b q) = levels v

theorem returns : Returns f x b (f (boardBit b x q)) q w := by
  have cert := solve f x b q w q.release
  refine ⟨cert,?_⟩
  intro s run
  have bound : sample x b q + 4 < q.rxBy := (reader_stop x b q).1
  have doneBy := (deadlines q).2
  have rxBy := Nat.le_trans (deadlines q).1 doneBy
  refine ⟨?_,(answer f x b q w _ run rxBy bound).2.2,?_⟩
  · intro i
    have done := atRest f x b q w i _ run doneBy (deadline x b i q)
    exact ⟨done.1,done.2.1⟩
  exact ((cert.2.2 _ run).2.1 6 _ (show sample x b q ≤ q.release by omega)).trans
    (delivered f x b q w)

theorem correct (good : b.good) : Returns f x b (f x) q w := by
  simpa only [b.label x good q] using returns f x b q w

theorem lateMarker (late : b.lag 4 6 = 3) (early : b.path + b.lag 5 6 = 0) :
    Returns f x b (f (q.slip x)) q w := by
  simpa only [boardBit,if_pos (b.phase.2.mpr ⟨late,early⟩)] using returns f x b q w

theorem first_bad (late : b.lag 4 6 = 3) (early : b.path + b.lag 5 6 = 0) :
    Returns f x b (f (force x)) := by
  exact lateMarker f x b .plain one late early

theorem only (v : Bool) (q : Pitch := .plain) (w : Wiring := one) :
    Returns f x b v q w ↔ v = f (boardBit b x q) := by
  constructor
  · intro got
    obtain ⟨s,run⟩ := got.1.1
    have eq := (got.2 s run).2.2.symm.trans (((returns f x b q w).2 s run).2.2)
    exact (by decide +kernel : ∀ u w : Bool, levels u = levels w → u = w) _ _ eq
  rintro rfl
  exact returns f x b q w

theorem fails (w : Wiring := one) : ¬Returns f x b (f x) q w ↔
    b.lag 4 6 = 3 ∧ b.path + b.lag 5 6 = 0 ∧ f (q.slip x) ≠ f x := by
  rw [only _ _ _ _ q w,← discrepancy x b f q,selected x b f q,ne_eq,eq_comm]

theorem repaired (w : Wiring := one) : Returns f x b (f x) .spare w := by
  rw [only _ _ _ _ .spare w]
  simp [boardBit,Pitch.slip]

end Pinwheel.Collective.SingleBus
