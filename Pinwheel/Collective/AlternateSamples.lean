import Pinwheel.Collective.AlternateExport

/-! Pin zero through the synchronizer, FIFO and successful pops. -/
namespace Pinwheel.Collective.Alternate

open Classical Program.StreamingReady Pipeline Strobe

variable {bus t n j i f q d : Nat} {c : Cell} {p : Program} {h : Execution bus p}
variable {s : Source bus} {mode : Duty}

def Duty.atRaw (m : Duty) (u : Nat) := u+m.cell.lowDuration.val-1

def sensed (s : Source bus) (m : Duty) (u : Nat) :=
  (s.chip.run.input (m.atRaw u)).rawInputs[0]

def returned (s : Source bus) (q j : Nat) :=
  (exportAt s q)[j]?.getD false

def inputBit (s : Source bus) (c : Cell) (i : Nat) :=
  (s.chip.run.input (i+c.lowDuration.val-1)).rawInputs[c.rxInput.val]

variable {stride : Nat}

theorem receiveAt (pos : 0 < i) (rx : c.receive) :
    Span.receive c (s.chip.run.state (i+1+c.lowDuration.val)) = [inputBit s c i] := by
  have eq : i+1+c.lowDuration.val = i+c.lowDuration.val-1+2 := by omega
  rw [Span.receive,if_pos rx,eq,sampling,inputBit]

theorem Served.input (go : Served s c t n) (size : Span.size c = stride) (rx : c.receive)
    (lt : j < n) : (s.ledger.record (t+stride*j+stride)).captured =
      (s.ledger.record (t+stride*j)).captured ++ [inputBit s c (t+stride*j)] := by
  obtain ⟨f,early,_⟩ := go.start
  have tx := go.run.input j (by rwa [go.length])
  simp only [size] at tx
  rwa [receiveAt (by omega) rx] at tx

theorem Served.scan (go : Served s c t n) (size : Span.size c = stride)
    (rx : c.receive) (le : j ≤ n) :
    (s.ledger.record (t+stride*j)).captured =
      List.ofFn (fun i : Fin j => inputBit s c (t+stride*i.val)) := by
  induction j
  · simpa using go.pristine.2
  rename_i j ih
  rw [Nat.mul_succ,←Nat.add_assoc,go.input size rx le,ih (by omega),List.ofFn_add]
  simp [List.ofFn_succ]

theorem Served.export (go : Served s c t n) (size : Span.size c = stride)
    (rx : c.receive) (stop : Closed s (t+stride*n) q) :
    exportAt s q = List.ofFn (fun i : Fin n => inputBit s c (t+stride*i.val)) := by
  have out := go.exported (by rw [size]; exact stop)
  rwa [size,go.scan size rx (Nat.le_refl _)] at out

theorem Served.sample (go : Served s c t n) (size : Span.size c = stride)
    (rx : c.receive) (stop : Closed s (t+stride*n) q) (lt : j < n) :
    returned s q j = inputBit s c (t+stride*j) := by
  rw [returned,go.export size rx stop,List.getElem?_ofFn,dif_pos lt]
  rfl

theorem Served.returned (go : Served s mode.cell t n)
    (stop : Closed s (t+8*n) q) (lt : j < n) :
    Alternate.returned s q j = sensed s mode (t+8*j) := by
  rw [go.sample (Duty.size mode) (by cases mode <;> rfl) stop lt]
  cases mode <;> rfl

end Pinwheel.Collective.Alternate
