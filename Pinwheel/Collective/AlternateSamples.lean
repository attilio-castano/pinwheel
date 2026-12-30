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

theorem Duty.receive (pos : 0 < i) :
    Span.receive mode.cell (s.chip.run.state (i+1+mode.cell.lowDuration.val)) = [sensed s mode i] := by
  have eq : i+1+mode.cell.lowDuration.val = mode.atRaw i+2 := by unfold atRaw; omega
  rw [Span.receive,eq,sampling,sensed]
  cases mode <;> rfl

theorem Served.input (go : Served s mode.cell t n) (lt : j < n) :
    (s.ledger.record (t+8*j+8)).captured =
      (s.ledger.record (t+8*j)).captured ++ [sensed s mode (t+8*j)] := by
  obtain ⟨f,early,_⟩ := go.start
  have tx := go.run.input j (by rwa [go.length])
  simp only [Duty.size] at tx
  rwa [Duty.receive (by omega)] at tx

theorem Served.scan (go : Served s mode.cell t n) (le : j ≤ n) :
    (s.ledger.record (t+8*j)).captured =
      List.ofFn (fun i : Fin j => sensed s mode (t+8*i.val)) := by
  induction j
  · simpa using go.pristine.2
  rename_i j ih
  rw [Nat.mul_succ,←Nat.add_assoc,go.input le,ih (by omega),List.ofFn_add]
  simp [List.ofFn_succ]

theorem Served.returned (go : Served s mode.cell t n)
    (stop : Closed s (t+8*n) q) (lt : j < n) :
    Alternate.returned s q j = sensed s mode (t+8*j) := by
  have out := go.exported (by rw [Duty.size]; exact stop)
  rw [Duty.size,go.scan (Nat.le_refl _)] at out
  rw [Alternate.returned,out,List.getElem?_ofFn,dif_pos lt]
  rfl

end Pinwheel.Collective.Alternate
