import Pinwheel.Collective.CatalanRows
import Pinwheel.Collective.SynthesisBooking

/-! Serialize the available checkpoints within each date, including across the seam. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {k d i j r s x y : Int} {a : Map}

abbrev Tape := List (List Int)

def Row (k b : Int) (w : Map) (rs : List Int) :=
  rise rs ∧ Valid k rs ∧ ∀ r ∈ rs, w (b+r+1) = w (b+r)+1

def Legal (k : Int) (w : Map) : Int → Tape → Prop
  | _, [] => True
  | b, rs::tape => Row k b w rs ∧ Legal k w (b+1) tape

def pulse (k b : Int) (rs : List Int) (vs : List Bool) (p : Int) :=
  if closed rs vs ((p-b)%k) then p else p+1

def emit (k : Int) : Int → Tape → List Bool → List Map
  | _, [], _ => []
  | b, rs::tape, vs =>
    pulse k b rs (vs.take rs.length) :: emit k (b+1) tape (vs.drop rs.length)

variable {rs : List Int} {vs ws : List Bool} {w f : Map}
  {b m : Int} {tape : Tape}

theorem Legal.all (ok : Legal k w b tape) : Valid k tape.flatten := by
  induction tape generalizing b
  · simp [Valid]
  rename_i rs tape ih
  obtain ⟨⟨_,valid,_⟩,rest⟩ := ok
  intro x hit
  rw [List.flatten_cons,List.mem_append] at hit
  exact hit.elim (valid x) (ih rest x)

theorem pulse.date (ok : Row k b w rs) (period : Period k m w) (vs : List Bool) :
    Date k w (pulse k b rs vs) := by
  constructor
  · intro p; unfold pulse; split <;> omega
  · intro p forced
    unfold pulse; split
    · rename_i hit
      have yes := ok.2.2 _ (closed.mem hit)
      let u := (p-b)/k
      have turn : b + (p-b)%k + u*k = p := by
        have := Int.emod_add_mul_ediv (p-b) k
        unfold u; rw [Int.mul_comm]; omega
      rw [← turn,Int.add_assoc,Int.add_comm (u*k),← Int.add_assoc] at forced
      rw [period.translate,period.translate] at forced
      omega
    rfl
  intro p
  unfold pulse
  rw [show p+k-b = p-b+k by omega,Int.add_emod_right]
  split <;> omega

theorem pulse.move (ok : rise rs) (vs) (b : Int) (lo : 0 ≤ i) (hi : i < k) :
    pulse k b rs vs (b+i) = b+1+wave rs vs i := by
  rw [wave.one ok]
  unfold pulse
  rw [show b+i-b = i by omega,Int.emod_eq_of_lt lo hi]
  split <;> omega

theorem emit.length (k b tape vs) : (emit k b tape vs).length = tape.length := by
  induction tape generalizing b vs <;> simp_all [emit]

theorem emit.valid (ok : Legal k w b tape) (period : Period k m w) (vs) :
    ∀ d ∈ emit k b tape vs, Date k w d := by
  induction tape generalizing b vs
  · simp [emit]
  rename_i rs tape ih
  obtain ⟨row,more⟩ := ok
  intro d hit
  rw [emit,List.mem_cons] at hit
  rcases hit with rfl | h
  · exact pulse.date row period _
  exact ih more _ d h

theorem emit.play (ok : Legal k w b tape) (len : vs.length = tape.flatten.length)
    (lo : 0 ≤ i) (hi : i < k) :
    run (emit k b tape vs) (b+i) = b+tape.length+wave tape.flatten vs i := by
  induction tape generalizing b vs i
  · simp [emit,wave,run]
  rename_i rs tape ih
  obtain ⟨row,more⟩ := ok
  rw [List.flatten_cons] at len
  have inside := wave.inside row.2.1 (vs.take rs.length) lo hi
  have rest : (vs.drop rs.length).length = tape.flatten.length := by
    simp [len]
  rw [emit,List.flatten_cons,wave.splitAt len,List.length_cons]
  change run _ (pulse _ _ _ _ (b+i)) = _
  rw [pulse.move row.1 _ _ lo hi,ih more rest inside.1 inside.2]
  omega

theorem emit.merge (k b tape) (same : vs.length = ws.length) :
    emit k b tape (List.zipWith (· || ·) vs ws) =
      List.zipWith both (emit k b tape vs) (emit k b tape ws) := by
  induction tape generalizing b vs ws
  · simp [emit]
  rename_i rs tape ih
  simp only [emit,List.zipWith_cons_cons,List.take_zipWith,List.drop_zipWith]
  rw [ih _ (by simp [same])]
  congr 1
  funext p
  unfold both pulse
  rw [closed.merge _ (by simp [same])]
  cases closed rs (vs.take rs.length) ((p-b)%k) <;>
    cases closed rs (ws.take rs.length) ((p-b)%k) <;> simp <;> omega

end Pinwheel.Collective.Catalan
