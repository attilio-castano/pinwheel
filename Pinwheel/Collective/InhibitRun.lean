import Pinwheel.Collective.SelfClockByte

/-! Check short pulse schedules by kernel reduction, preserving the two-stage raw-pin contract. -/
namespace Pinwheel.Collective.Inhibit

open Program.StreamingReady Pipeline Cycle Sink

variable {a t n f i j k q m r v : Nat} {p : Program} {h : Execution a p} {d : Profile}
  {c : Cursor}

structure Letter where
  gate : Bool
  drive : Bool
  deriving DecidableEq, Repr

def sense (l : Letter) (own : Bool) := l.gate && (l.drive || own)

structure Result where
  finish : Cursor
  paid : Nat
  trace : List Bool
  deriving DecidableEq, Repr

def run (d : Profile) (c : Cursor) : List Letter → Result
  | [] => ⟨c,0,[]⟩
  | l::w =>
    let b := sense l c.now
    let rest := run d (move d c b) w
    ⟨rest.finish, (ask c b).toNat+rest.paid, c.now::rest.trace⟩

def out (h : Execution a p) (t : Nat) := SelfClock.sink (h.state t).pins

def Fits (d : Profile) (h : Execution a p) (t : Nat) (w : List Letter) :=
  ∀ i, (u : i < w.length) → d.matchAt h (t+i) = sense w[i] (out h (t+i))

def Shows (h : Execution a p) (t : Nat) (bits : List Bool) :=
  ∀ i, (u : i < bits.length) → out h (t+i) = bits[i]

variable {w : List Letter} {l : Letter}

theorem out_pin {s : Bool} (eq : (h.state t).pins = pin s) : out h t = s := by
  unfold out
  rw [eq]
  cases s <;> decide +kernel

theorem Fits.tail (ok : Fits d h t (l::w)) : Fits d h (t+1) w := by
  intro i u
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact ok (i+1) (by simpa using u)

theorem step (ok : Fits d h t w) (fuel : 0 < n)
    (on : On d h t c ((run d c w).paid+n)) :
    On d h (t+w.length) (run d c w).finish n ∧ Shows h t (run d c w).trace := by
  induction w generalizing c t
  · exact ⟨by simpa [run] using on,fun i u => by simp [run] at u⟩
  rename_i l w ih
  have head := ok 0 (by simp)
  simp only [Nat.add_zero,List.getElem_cons_zero,out_pin on.now] at head
  simp only [run,Nat.add_assoc] at on
  obtain ⟨endAt, trace⟩ := ih ok.tail (on.step (by omega) head)
  refine ⟨?_,?_⟩
  · simpa [run,Nat.add_assoc,Nat.add_comm 1] using endAt
  intro i u
  cases i
  · exact out_pin on.now
  · rename_i i
    simpa [Nat.add_assoc,Nat.add_comm 1,run] using trace i (by simpa [run] using u)

def slot (g : Nat → α) := (List.range 12).map g

theorem realize {g : Nat → Letter} {v : Nat → Bool} {s : Cursor}
    (cert : run d c (slot g) = ⟨s,m,slot v⟩) (fuel : 0 < n)
    (on : On d h t c (m+n))
    (samples : ∀ i, i < 12 → d.matchAt h (t+i) = sense (g i) (out h (t+i))) :
    On d h (t+12) s n ∧ ∀ i, i < 12 → out h (t+i) = v i := by
  have ok : Fits d h t (slot g) := by
    intro i u
    simp [slot] at u ⊢
    exact samples i u
  have e := step ok fuel (c:=c) (by rw [cert]; exact on)
  rw [cert] at e
  simpa [Shows,slot] using e

end Pinwheel.Collective.Inhibit
