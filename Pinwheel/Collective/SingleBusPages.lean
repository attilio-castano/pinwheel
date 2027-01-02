import Pinwheel.Collective.SingleBusFinish

/-! Follow a block of 32 independent pulse rows. Every row restores its
first level on its last clock. That clock is visible on the bus. -/
namespace Pinwheel.Collective.SingleBus

open Program.StreamingReady
open Flow.Quiet.CellRun

variable {a n t j : Nat} {p : Program} {h : Sensor.Device a p}
  {f : Table} {q : Pitch}

def pc (j : Nat) := BitVec.ofNat 7 (4+j)

theorem pc_next (j : Nat) : pc j + 1 = pc (j+1) := by
  simp [pc,← BitVec.ofNat_add,Nat.add_assoc]

theorem Loaded.page (z : Loaded h (source f 5 q) n) (lt : j < 32) :
    p.fetch (pc j).toNat = some (store f j q).op := by
  apply z.atRow
  rw [show (pc j).toNat = 4+j by simp [pc]; omega]
  change ([gap 358,waitLow,(shift 5 q).op,gap (q.beginAt-453)] ++ pages f q ++ [.halt])[4+j]? = _
  rw [List.getElem?_append_left (by simp [pages]; omega),List.getElem?_append_right (by simp)]
  simp [pages,lt]

theorem Loaded.endPage (z : Loaded h (source f 5 q) n) :
    p.fetch (pc 32).toNat = some .halt := by
  exact z.atRow rfl

theorem Loaded.atPage (z : Loaded h (source f 5 q) n) (ok : Silent h t 4 0)
    (le : j ≤ 32) : Cut (h.state (t+q.width*j)) (pc j) 0 := by
  induction j
  · exact ok.cut
  rename_i j ih
  obtain ⟨_,next,_⟩ := emit (h:=h.toExecution) (r:=store f j q) (ih (by omega))
    (z.page (by omega)) rfl rfl rfl
  rw [pc_next,show (store f j q).period = q.width-1 by cases q <;> rfl,
    show t+q.width*j+1+(q.width-1) = t+q.width*(j+1) by
      cases q <;> simp only [Pitch.width] <;> omega] at next
  exact next

theorem Loaded.during (z : Loaded h (source f 5 q) n) (ok : Silent h t 4 0)
    {u : Nat} (lo : t+1 ≤ u) (hi : u < t+1+q.size) :
    (h.state u).pins = output (!cell f (u-(t+1)) q) := by
  let j := (u-(t+1))/q.width
  have lt : j < 32 := by
    unfold j
    cases q <;> simp only [Pitch.size,Pitch.width] at * <;> omega
  have place : u = t+q.width*j+1+(u-(t+1))%q.width := by
    have := Nat.div_add_mod (u-(t+1)) q.width
    unfold j
    omega
  have rem := Nat.mod_lt (u-(t+1)) (show 0 < q.width by cases q <;> decide)
  obtain ⟨⟨low,high⟩,_,last⟩ := emit (h:=h.toExecution) (r:=store f j q)
    (z.atPage ok (Nat.le_of_lt lt)) (z.page lt) rfl rfl rfl
  rw [show (store f j q).firstHigh (t+q.width*j+1) = t+q.width*j+1+q.first by cases q <;> rfl] at low high
  rw [show (store f j q).period = q.width-1 by cases q <;> rfl] at high last
  have inv (x : Bool) : output (!x) = Comparison.sink (if x then 0 else 1) := by cases x <;> rfl
  rw [inv,cell,physical]
  split
  · exact high u (by omega) (by omega)
  by_cases late : u = t+q.width*j+1+(q.width-1)
  · exact (congrArg (fun i => (h.state i).pins) late).trans last
  exact low u (by omega) (by omega)

theorem Loaded.playAll (z : Loaded h (source f 5 q) n) (ok : Silent h t 4 0) :
    Report h.state (play f (t+1) q) (t+1+(q.size-1)) (.collecting []) := by
  have cut := z.atPage ok (j:=32) (by decide)
  rw [show t+1+(q.size-1) = t+q.width*32 by cases q <;> rfl]
  apply halt ((clean (ok.normal _)).mp cut) z.endPage z.idle
  all_goals have width : q.size = q.width*32 := Nat.mul_comm _ _
  · intro u hu
    unfold play
    split
    · exact z.during ok (by omega) (by omega)
    exact ok.idle u (by omega) (by omega)
  intro u hu
  exact if_neg (by omega)

end Pinwheel.Collective.SingleBus
