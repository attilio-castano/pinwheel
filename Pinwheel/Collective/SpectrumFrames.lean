import Pinwheel.Collective.RepairClosed
import Pinwheel.Collective.CadenceBoard

/-! A collection of independent cooldowns acts as a bank of integer ceiling transforms. -/
namespace Pinwheel.Collective.Spectrum

open Cycle Stages Cadence

variable {g d k K W n i m t j : Nat} {gs us : List Nat} {I : Type}
  {r : I → Nat} {vs : I → List Nat}

def frame (W g : Nat) := on g ++ off (W-g)
def encode (W : Nat) (gs : List Nat) := gs.flatMap (frame W)
def fee (d g : Nat) := (g+d-1)/d
def bill (d : Nat) (gs : List Nat) := (gs.map (fee d)).sum
def Wide (W d : Nat) (gs : List Nat) := ∀ g ∈ gs, g+d ≤ W

theorem count (pos : 0 < d) (g : Nat) : hits d 0 (on g) = fee d g := by
  have eq := Repair.cycles pos (on g)
  rw [Repair.noOpen,Nat.add_zero,show (on g).count true = g by simp [on]] at eq
  have := Cycle.closed (on g) pos
  symm
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  rw [Nat.succ_mul,Nat.mul_comm _ d]
  omega

theorem bump (pos : 0 < d) (g : Nat) :
    fee d (g+1) = fee d g + if d ∣ g then 1 else 0 := by
  rw [fee,fee,show g+1+d-1 = g+d-1+1 by omega,Nat.succ_div]
  simp only [show g+d-1+1 = g+d by omega,← Nat.dvd_add_iff_left (Nat.dvd_refl _)]

theorem frameBill (pos : 0 < d) (W g : Nat) : hits d 0 (frame W g) = fee d g := by
  have quiet := Blocks.quiet (w := off (W-g)) (q := act d (on g) 0) d
    (fun _ _ _ => by simp [off,List.getElem?_replicate])
  rw [frame,hits_append,quiet.1,Nat.add_zero,count pos]

theorem padded (wide : g+d ≤ W) : Padded d (frame W g) := by
  refine ⟨on g ++ off (W-g-d),?_⟩
  rw [frame,List.append_assoc,off,off,off,List.replicate_append_replicate,Nat.sub_add_cancel (by omega)]

theorem width (wide : Wide W d gs) : (encode W gs).length = W*gs.length := by
  induction gs
  · simp [encode]
  rename_i g gs ih
  have head := wide g (by simp)
  have eq := ih (fun x hx => wide x (by simp [hx]))
  rw [show encode W (g::gs) = frame W g ++ encode W gs by rfl,List.length_append,eq,List.length_cons,Nat.mul_succ]
  simp [frame,on,off]
  omega

theorem add (d : Nat) (gs us : List Nat) :
    bill d (gs++us) = bill d gs + bill d us := by
  simp [bill]

theorem read (pos : 0 < d) (wide : Wide W d gs) : hits d 0 (encode W gs) = bill d gs := by
  induction gs
  · rfl
  rename_i g gs ih
  have head := wide g (by simp)
  have eq := ih (fun x hx => wide x (by simp [hx]))
  rw [show encode W (g::gs) = frame W g ++ encode W gs by rfl,hits_append,frameBill pos,
    (padded head).clear pos,eq]
  simp [bill]

theorem suffix (wide : Wide W d gs) (ne : gs ≠ []) : Padded d (encode W gs) := by
  induction gs
  · simp at ne
  rename_i g gs ih
  by_cases last : gs = []
  · subst gs
    simpa [encode] using padded (wide g (by simp))
  obtain ⟨w,eq⟩ := ih (fun x hx => wide x (by simp [hx])) last
  refine ⟨frame W g++w,?_⟩
  rw [show encode W (g::gs) = frame W g ++ encode W gs by rfl,eq,List.append_assoc]

end Pinwheel.Collective.Spectrum
