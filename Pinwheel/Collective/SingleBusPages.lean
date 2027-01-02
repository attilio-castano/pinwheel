import Pinwheel.Collective.SingleBusFinish

/-! Follow a block of 32 independent pulse rows. Every row restores its
first level on its last clock. That clock is visible on the bus. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady
open Flow.Quiet.CellRun

variable {a n t j : Nat} {p : Program} {h : Sensor.Device a p}
  {f : Table}

def pc (j : Nat) := BitVec.ofNat 7 (4+j)

theorem pc_next (j : Nat) : pc j + 1 = pc (j+1) := by
  simp [pc,← BitVec.ofNat_add,Nat.add_assoc]

theorem Loaded.page (z : Loaded h (source f 5) n) (lt : j < 32) :
    p.fetch (pc j).toNat = some (store f j).op := by
  apply z.atRow
  rw [show (pc j).toNat = 4+j by simp [pc]; omega]
  change ([gap 358,waitLow,(shift 5).op,gap 451] ++ pages f ++ [.halt])[4+j]? = _
  rw [List.getElem?_append_left (by simp [pages]; omega),List.getElem?_append_right (by simp)]
  simp [pages,lt]

theorem Loaded.endPage (z : Loaded h (source f 5) n) :
    p.fetch (pc 32).toNat = some .halt := by
  exact z.atRow rfl

theorem Loaded.atPage (z : Loaded h (source f 5) n) (ok : Silent h t 4 0)
    (le : j ≤ 32) : Cut (h.state (t+28*j)) (pc j) 0 := by
  induction j
  · exact ok.cut
  rename_i j ih
  obtain ⟨_,next,_⟩ := emit (h:=h.toExecution) (r:=store f j) (ih (by omega))
    (z.page (by omega)) rfl rfl rfl
  rw [pc_next,show (store f j).period = 27 by rfl,
    show t+28*j+1+27=t+28*(j+1) by omega] at next
  exact next

theorem Loaded.during (z : Loaded h (source f 5) n) (ok : Silent h t 4 0)
    {u : Nat} (lo : t+1 ≤ u) (hi : u < t+1+896) :
    (h.state u).pins = output (!cell f (u-(t+1))) := by
  let j := (u-(t+1))/28
  have lt : j < 32 := by unfold j; omega
  obtain ⟨⟨low,high⟩,_,last⟩ := emit (h:=h.toExecution) (r:=store f j)
    (z.atPage ok (Nat.le_of_lt lt)) (z.page lt) rfl rfl rfl
  rw [show (store f j).firstHigh (t+28*j+1) = t+28*j+1+14 by rfl] at low high
  rw [show (store f j).period = 27 by rfl] at high last
  have inv (x : Bool) : output (!x) = Comparison.sink (if x then 0 else 1) := by cases x <;> rfl
  rw [inv,cell,physical]
  split
  · exact high u (by unfold j; omega) (by unfold j; omega)
  by_cases late : u = t+28*j+1+27
  · exact (congrArg (fun i => (h.state i).pins) late).trans last
  exact low u (by unfold j; omega) (by unfold j at late; omega)

theorem Loaded.playAll (z : Loaded h (source f 5) n) (ok : Silent h t 4 0) :
    Report h.state (play f (t+1)) (t+1+895) (.collecting []) := by
  have cut := z.atPage ok (j:=32) (by decide)
  apply halt ((clean (ok.normal _)).mp cut) z.endPage z.idle
  · intro u hu
    unfold play
    split
    · exact z.during ok (by omega) (by omega)
    exact ok.idle u (by omega) (by omega)
  intro u hu
  exact if_neg (by omega)

end Pinwheel.Collective.SingleBus
