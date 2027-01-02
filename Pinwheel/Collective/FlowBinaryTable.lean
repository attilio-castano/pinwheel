import Pinwheel.Collective.FlowBinaryEdit
import Pinwheel.Collective.FlowEntropyBound

/-! One local bit and one public bit suffice. Apply exactly the same
walk as the larger libraries. Price the two kinds of step separately. -/
namespace Pinwheel.Collective.Flow.Binary

open Crossing Colors Screen Duplex

variable {n t : Nat} {f : SetOf n → SetOf n} {x : SetOf n}
local instance tableEq : DecidableEq (SetOf n) := InPlace.equal

def block (s : Hub.Step (SetOf n)) := center (List.finRange n) s.to s.merge

def table (f : SetOf n → SetOf n) := Hub.compile block f

theorem implements : Hub.Implements (n:=n) block emit := by
  exact fun _ _ => center_ok List.mem_finRange (List.nodup_finRange _)

theorem paid : Hub.Priced (n:=n) block (price n false) (price n true) := by
  intro s
  have h := center_cost (y:=s.to) (b:=s.merge) (g:=List.finRange n) List.mem_finRange
  rw [List.length_finRange] at h
  cases e : s.merge <;> simpa [block,e] using h

theorem bound : (table f).length ≤ (64*n-49)*2^n := by
  have r : price n false ≤ price n true + price n true := by simp [price]; omega
  have u : price n false + price n true = 64*n-49 := by simp [price]; omega
  rw [←u]
  exact paid.table r

theorem correct : Does (List.finRange n) (enroll x) (table f) (enroll (f x)) := by
  exact implements.table

theorem universal : Entropy.Universal (n:=n) emit ((64*n-49)*2^n) := by
  exact fun f => ⟨table f,bound,fun _ => correct⟩

end Pinwheel.Collective.Flow.Binary
