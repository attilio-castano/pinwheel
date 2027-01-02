import Pinwheel.Collective.SwitchCapacity
import Pinwheel.Collective.SelfClockRigid

/-! Protect a spare zero. Once occupied, clearing it requires an empty off state. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {qs : List (Option Nat)} {δ g : Nat → Nat}

def protect (c : Frame) : Frame := ⟨fun j => j == 0 || c.gate j, forced c⟩

theorem find_protect (K b : Nat) (c : Frame) : seek K (protect c) b = seek K c b := by
  have e : forced (protect c) = forced c := by
    funext j
    cases h : c.gate j <;> simp [forced,protect,h]
  simp [seek,e]

theorem protected_step (nz : q ≠ some 0) : step K (protect c) q = step K c q := by
  cases q
  · simp [step,find_protect]
  · rename_i j
    have e : j ≠ 0 := fun eq => nz (congrArg some eq)
    have h : (protect c).gate j = c.gate j := by simp [protect,e]
    simp only [step,h,find_protect]

theorem protect_ghost (K : Nat) (w : List Frame) :
    (SelfClock.run K (some 0) (w.map protect)).1 = some 0 := by
  induction w
  · rfl
  · simp [SelfClock.run,step,show ∀ c, (protect c).gate 0 = true by simp [protect], *]

theorem shut_zero (h : c.gate 0 = false) : step K c (some 0) = step K c none := by
  simp only [step,h,Bool.false_eq_true,if_false,seek]
  congr 1
  funext i
  cases i <;> simp [forced,h]

theorem distinct_out {α β : Type} {zs : List α} {op : α → β} {x y : α}
    (h : (zs.map op).Nodup) (hx : x ∈ zs) (hy : y ∈ zs) (eq : op x = op y) : x = y := by
  induction zs
  · simp at hx
  rename_i z zs ih
  rw [List.map_cons,List.nodup_cons] at h
  rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
  · rfl
  · exact False.elim (h.1 (List.mem_map.mpr ⟨_,hy,eq.symm⟩))
  · exact False.elim (h.1 (List.mem_map.mpr ⟨_,by assumption,eq⟩))
  · exact ih h.2 hx hy

theorem hold_zero (off : none ∈ qs) (inj : (qs.map (step K c)).Nodup)
    (free : some 0 ∉ qs.map (step K c)) : some 0 ∉ qs := by
  intro zero
  cases e : c.gate 0
  · cases distinct_out inj zero off (shut_zero e)
  · exact free (List.mem_map.mpr ⟨_,zero,by simp [step,e]⟩)

theorem map_protect (nz : some 0 ∉ qs) : qs.map (step K (protect c)) = qs.map (step K c) := by
  apply List.map_congr_left
  intro i hi
  exact protected_step fun e => nz (e ▸ hi)

end Pinwheel.Collective.Switch
