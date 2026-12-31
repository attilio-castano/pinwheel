import Pinwheel.Collective.AlternateWave

/-! A timed mask is any unguarded word with no TX or RX
and the same designated output pattern including the last
cycle. Certify one period and get the trace for every count. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f k d : Nat} {c : Cell} {p : Program} {h : Execution bus p}

open Comparison
open Feedback.Drain (Fell)

structure Pattern (c : Cell) (q : Nat) (out : Nat → Pins) : Prop where
  noTx : c.transmit = false
  noRx : c.receive = false
  size : Span.size c = q
  entry : ∀ b, c.basePins false b = c.lowPins
  wave : ∀ last, ∀ i : Fin q, (Span.pins c last false)[i.val]? = some (out (i.val+1))

structure Timed (h : Execution bus p) (c : Cell) (t n : Nat) : Prop where
  audit : Nonempty (Ledger h)
  cmd : ∃ f, f+2 = t ∧ Issue h c f (n+1) ∧ ∀ i, i ≤ f → (h.state i).pins = {}
  last : Alignment.Final h t

def Trace (h : Execution bus p) (t q : Nat) (out : Nat → Pins) :=
  ∀ d, 0 < d → d ≤ q → (h.state (t+d)).pins = out d

variable {q : Nat} {out : Nat → Pins}

theorem Pattern.step (u : Pattern c q out) (l : Ledger h)
    (go : Span.Ready (h.state t) c (k+1) 0) :
    Trace h t q out ∧ Span.Next (h.state (t+q)) c k 0 := by
  have can : (h.state t).canReserve := by
    simp [State.canReserve,State.rxReady,State.txReady,go.2.2.1,Instruction.cell,u.noTx,u.noRx]
  obtain ⟨pins,next,_⟩ := Span.cell l go can (bit := false) (by simp [u.noTx])
  rw [u.size] at next
  refine ⟨?_,next⟩
  intro d lo hi
  let a : Fin q := ⟨d-1,by omega⟩
  have on := u.wave (decide (k+1 = 1)) a
  have bound := List.getElem?_eq_some_iff.mp on
  obtain ⟨lt,eq⟩ := bound
  have see := (pins.get _ lt).trans eq
  rwa [show t+1+a.val = t+d by dsimp [a]; omega,show a.val+1 = d by dsimp [a]; omega] at see

theorem Pattern.chain (u : Pattern c q out) (l : Ledger h)
    (go : Span.Next (h.state t) c k 0) :
    (∀ j, j < k → Trace h (t+q*j) q out) ∧ Fetch (h.state (t+q*k)) 1 := by
  induction k generalizing t
  · simpa using And.intro (show ∀ j, j < 0 → Trace h (t+q*j) q out from fun _ lt => by omega)
      (show Fetch (h.state t) 1 from go)
  rename_i k ih
  obtain ⟨pulse,next⟩ := u.step l (show Span.Ready (h.state t) c (k+1) 0 from go)
  obtain ⟨tail,halt⟩ := ih next
  refine ⟨?_,by rwa [Nat.mul_succ,Nat.add_comm (q*k),←Nat.add_assoc]⟩
  rintro (_|j) lt
  · simpa using pulse
  rw [Nat.mul_succ,Nat.add_comm (q*j),←Nat.add_assoc]
  exact tail j (by omega)

theorem Timed.completed (go : Timed h c t n) (u : Pattern c q out) :
    (∀ i, i < t → (h.state i).pins = {}) ∧ (h.state t).pins = c.lowPins ∧
    (∀ j, j ≤ n → Trace h (t+q*j) q out) ∧ Fell h (t+q*(n+1)) ∧
    Resting h (t+q*(n+1)+1) := by
  obtain ⟨f,rfl,start,quiet⟩ := go.cmd
  obtain ⟨phase,pc,left⟩ := start.fetch
  obtain ⟨ready,pins⟩ := Span.prime (h := h) (row := 0)
    ⟨phase,pc⟩ start.word left start.pos (b := f+2) (fun _ lo hi => by omega)
    (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨l⟩ := go.audit
  have first : Span.Next (h.state (f+2)) c (n+1) 0 := by
    rw [Span.Next,if_neg (by omega)]; exact ready
  obtain ⟨seen,halt⟩ := u.chain l first
  refine ⟨?_,?_,fun j le => seen j (Nat.lt_succ_of_le le),?_⟩
  · intro i lt
    by_cases before : i ≤ f
    · exact quiet i before
    rw [show i = f+1 by omega,h.transition]
    simp [Program.StreamingReady.step,(h.runtime f).1,start.cmd,start.ok,State.start,go.last.openPin]
  · exact pins.trans (u.entry _)
  obtain ⟨idle,off⟩ := halts (h := h) (t := f+2+q*(n+1)) halt go.last.last
  refine ⟨⟨by simp [halt.1,Phase.busy],off⟩,?_⟩
  intro i le
  exact (idleAfter (h := h) (t := f+2+q*(n+1)+1) (Or.inl off) idle
    (fun j lo _ => go.last.quiet j (by omega)) le).1.trans go.last.openPin

theorem Timed.wave (go : Timed h c t n) (u : Pattern c q out) :
    (∀ i, i < t → (h.state i).pins = {}) ∧ (h.state t).pins = c.lowPins ∧
    (∀ j, j ≤ n → Trace h (t+q*j) q out) ∧ Fell h (t+q*(n+1)) := by
  obtain ⟨before,pin,wave,fall,_⟩ := go.completed u
  exact ⟨before,pin,wave,fall⟩

end Pinwheel.Collective.Alternate
