import Pinwheel.Collective.FlowPeriodicRead

/-! One public clock, sample position and active-low policy for all
programs and target bits at a given width. The environment hypotheses
include the wiring, meter timing and available streaming credits. -/
namespace Pinwheel.Collective.Flow.Periodic

open Binary Colors Screen Duplex

variable {n t : Nat} {f : SetOf n → SetOf n} {x : SetOf n}
variable {i : Fin n}

def installed (f : SetOf n → SetOf n) (x : SetOf n) (i : Fin n) :=
  code x [] ++ fixed f ++ observe i []

def tape (f : SetOf n → SetOf n) (x : SetOf n) (i : Fin n) := (installed f x i).map emit

def sampleAt (n : Nat) := 5*limit n+9

def slots (n : Nat) := 5*(limit n+3)

theorem public_clock : (installed f x i).map Prod.fst = rhythm (limit n+3) := by
  rw [installed,List.map_append,List.map_append,markers,fixed_clock.1,observe,markers,length]
  simp only [List.length_nil,rhythm,←List.flatten_append,List.replicate_append_replicate]
  congr 2
  omega

theorem count : (tape f x i).length = slots n := by
  rw [tape,List.length_map]
  exact length_of public_clock

theorem answer :
    Listen.Gives (List.finRange n) (forget initial) (tape f x i)
      (enroll (f x)) (sampleAt n) (!f x i) := by
  have z : Does (List.finRange n) (forget initial) (code x []) (enroll x) := load List.mem_finRange
  have h := (test_vote (x:=f x) (j:=i) (l:=[]) List.mem_finRange).prefix (z.thenDo (fixed_effect (f:=f)))
  have p : 5 + 5 * limit n + 4 = sampleAt n := by unfold sampleAt; omega
  simpa [tape,installed,fixed_clock.2,duration,p] using h

open Program.StreamingReady Pipeline

variable {p q : Nat} {board : Inhibit.Board p (Fin n)} {b c : Program}
  {meter : Execution p b} {rx : Execution q c}

theorem device (r : Listen.Read board meter rx (List.finRange n) t (tape f x i) (sampleAt n) true) :
    Cadence.Sample rx (t+1) (stamp t (slots n) (slots n+(!f x i).toNat-1)) (f x i = true) := by
  simpa only [count] using (answer (f:=f) (x:=x) (i:=i)).low r

theorem four : slots 4 = 5775 ∧ sampleAt 4 = 5769 := by
  decide +kernel

end Pinwheel.Collective.Flow.Periodic
