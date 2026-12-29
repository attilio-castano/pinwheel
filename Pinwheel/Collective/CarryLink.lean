import Pinwheel.Collective.CarryIO

/-! Four step histories on a common clock. Independent supplies
of encoded operands, a high guard on X and ordinary RX on G. -/
namespace Pinwheel.Collective.Carry

open Program.StreamingReady Pipeline Comparison

def line (s r : Pins) : Bool := !s.enabled[0] && !r.enabled[0]

variable {a t n : Nat} {s r : Source a} {h : Circuit a} {d : Reader a}

/-- The two shared lines, ideal pulls and pre-edge reads. -/
structure Connected (s r : Source a) (h : Circuit a) (d : Reader a) : Prop where
  x : ∀ j, input h j = line (s.state j).pins (r.state j).pins
  g : ∀ j, (d.input j).rawInputs[0] = line (h.state j).pins (d.state j).pins

def first (xs : List Pair) := (xs.map Prod.fst).flatMap left
def second (xs : List Pair) := (xs.map Prod.snd).flatMap right

private theorem block : ∀ a b : Bool,
    ((left a).flatMap symbol).length = ((right b).flatMap symbol).length ∧
    List.zipWith line ((left a).flatMap symbol) ((right b).flatMap symbol) = frame (a,b) := by
  decide +kernel

theorem coupled (xs : List Pair) :
    List.zipWith line ((first xs).flatMap symbol) ((second xs).flatMap symbol) =
      xs.flatMap frame := by
  induction xs
  · rfl
  rename_i ab xs ih
  obtain ⟨len, eq⟩ := block ab.1 ab.2
  simp only [first, second, List.map_cons, List.flatMap_cons, List.flatMap_append,
    List.zipWith_append len, eq] at ih ⊢
  rw [ih]

private theorem raw (net : Connected s r h d) (xs ys : List Pins)
    (a : Emits s t xs) (b : Emits r t ys) : Sees h t (List.zipWith line xs ys) := by
  induction xs generalizing t ys
  · trivial
  rename_i x xs ih
  cases ys
  · trivial
  rename_i y ys
  exact ⟨by rw [net.x, a.1, b.1], ih _ a.2 b.2⟩

private theorem decode (net : Connected s r h d) (bs : List Bool)
    (out : observe h (t+1) n = bs.map drive)
    (idle : ∀ i, i < n → (d.state (t+28+35*i)).pins = {}) :
    samples d t n = bs := by
  induction n generalizing bs t
  · cases bs <;> simp_all [observe, samples]
  rename_i n ih
  cases bs
  · simp [observe] at out
  rename_i b bs
  simp only [observe, List.map_cons, List.cons.injEq] at out
  have release : (d.state (t+28)).pins = {} := by simpa using idle 0 (by omega)
  rw [samples, net.g, release, show t+28=t+1+27 by omega, out.1]
  congr 1
  · cases b <;> rfl
  apply ih
  · rw [show t+35+1=t+1+35 by omega]
    exact out.2
  intro i lt
  rw [show t+35+28+35*i = t+28+35*(i+1) by omega]
  exact idle (i+1) (by omega)

@[simp] theorem samples_length (d : Reader a) (t n : Nat) : (samples d t n).length = n := by
  induction n generalizing t <;> simp_all [samples]

structure Feed {s : Source a} (l : Ledger s) (t : Nat) (xs : List Bool) : Prop where
  pre : Span.Next (s.state t) tx xs.length
  initial : (l.record t).consumed = []
  supplied : l.Supplied t 5 [] xs

def stored {d : Reader a} (l : Ledger d) (t : Nat) :=
  (l.record t).exported ++ (l.record t).rxQueued.flatMap Program.Streaming.Chunk.rxBits ++
    (d.state t).pendingRx

/-- Any width allowed by the ready states. The final result is the
exported prefix followed in order by the actual RX queue and shifter.
No restriction on simultaneous permitted host traffic. -/
theorem sum (xs : List Pair) (leftLog : Ledger s) (rightLog : Ledger r) (rxLog : Ledger d)
    (net : Connected s r h d)
    (leftData : Feed leftLog t (first (xs ++ [(false,false)])))
    (rightData : Feed rightLog t (second (xs ++ [(false,false)])))
    (armed : Live (h.state (t+3)) 0 (4*(xs.length+1)))
    (pre : Span.Next (d.state t) rx (xs.length+1))
    (empty : (rxLog.record t).captured = [])
    (space : Room d t (xs.length+1)) :
    (stored rxLog (t + 35*(xs.length+1))).length = xs.length+1 ∧
    number (stored rxLog (t + 35*(xs.length+1))) =
      number (xs.map Prod.fst) + number (xs.map Prod.snd) := by
  have a := (send leftLog _ _ leftData.pre leftData.initial leftData.supplied).1
  have b := (send rightLog _ _ rightData.pre rightData.initial rightData.supplied).1
  have x := raw net _ _ a b
  rw [coupled] at x
  obtain ⟨bs, pins, value⟩ := pinSum xs x armed
  obtain ⟨idle, order, _⟩ := listen rxLog _ pre space
  have releases : ∀ i, i < xs.length+1 → (d.state (t+28+35*i)).pins = {} := by
    intro i hi
    have pin := idle.get (27+35*i) (by rw [List.length_replicate]; omega)
    rw [show t+28+35*i = t+1+(27+35*i) by omega, pin, List.getElem_replicate]
  have result := decode net bs pins releases
  have storedEq : (rxLog.record (t+35*(xs.length+1))).captured =
      stored rxLog (t+35*(xs.length+1)) := (rxLog.consistent _).2.rxOrder
  rw [← storedEq, order, empty, List.nil_append, samples_length, result, value]
  exact ⟨rfl,rfl⟩

end Pinwheel.Collective.Carry
