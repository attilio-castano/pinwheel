import Pinwheel.Collective.CatalanTape

/-! Translate arbitrary variable-slot layouts to a list of cuts and back. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {k d i j r s x y : Int} {a : Map}

variable {b : Int} {w f g : Map} {rs : List Int} {ds : List Map} {tape : Tape}

/-- Permission to hold at b+r exactly when r is a listed cut.
The zeros permitted by a particular word can be fewer. -/
def Masked (k : Int) (w : Map) : Int → Tape → List Map → Prop
  | _, [], [] => True
  | b, rs::tape, f::ds => Date k w f ∧
    (∀ i, 0 ≤ i → i < k → f (b+i) = b+i → i ∈ rs) ∧
    Masked k w (b+1) tape ds
  | _, _, _ => False

def encodeDate (b : Int) (rs : List Int) (f : Map) :=
  rs.map (fun i => decide (f (b+i) = b+i))

theorem encodeDate.pulse_eq (pos : 0 < k) (period : Period k m w) (row : Row k b w rs)
    (good : Date k w f) (support : ∀ i, 0 ≤ i → i < k → f (b+i) = b+i → i ∈ rs) :
    pulse k b rs (encodeDate b rs f) = f := by
  funext p
  obtain ⟨z,lo,hi⟩ := window pos b p
  let i := p-z*k-b
  have small : 0 ≤ i ∧ i < k := by unfold i; omega
  have eq : pulse k b rs (encodeDate b rs f) (b+i) = f (b+i) := by
    unfold pulse encodeDate
    rw [show b+i-b = i by omega,Int.emod_eq_of_lt small.1 small.2]
    rw [closed.read _ _ _ (by simpa using support i small.1 small.2)]
    simp only [decide_eq_true_eq]
    have := good.move (b+i); split <;> omega
  rw [show b+i = p-z*k by unfold i; omega,(pulse.date row period _).turn.retreat,good.turn.retreat] at eq
  omega

theorem Masked.encode (mask : Masked k w b tape ds) (ok : Legal k w b tape)
    (pos : 0 < k) (period : Period k m w) :
    ∃ vs, vs.length = tape.flatten.length ∧ emit k b tape vs = ds := by
  induction tape generalizing b ds
  · cases ds
    · exact ⟨[],rfl,rfl⟩
    contradiction
  rename_i rs tape ih
  cases ds
  · contradiction
  rename_i d ds
  obtain ⟨date,legal,more⟩ := mask
  obtain ⟨row,rest⟩ := ok
  obtain ⟨vs,len,same⟩ := ih more rest
  have n : (encodeDate b rs d).length = rs.length := List.length_map _
  refine ⟨encodeDate b rs d ++ vs,by simp [n,len],?_⟩
  rw [emit,← n,List.take_left,List.drop_left,encodeDate.pulse_eq pos period row date legal,same]

theorem emit.masked (ok : Legal k w b tape) (period : Period k m w) (vs) :
    Masked k w b tape (emit k b tape vs) := by
  induction tape generalizing b vs
  · trivial
  rename_i rs tape ih
  obtain ⟨row,more⟩ := ok
  refine ⟨pulse.date row period _,?_,ih more _⟩
  intro i u v hit
  unfold pulse at hit
  rw [show b+i-b = i by omega,Int.emod_eq_of_lt u v] at hit
  split at hit
  · exact closed.mem (by assumption)
  omega

def CanShift (k b : Int) (w : Map) (tape : Tape) :=
  ∀ d, 0 ≤ d → d < k → ∃ ds, Masked k w b tape ds ∧
    ∀ i, 0 ≤ i → i < k → run ds (b+i) = b+tape.length+max 0 (i-d)

def sendTape (k b : Int) (tape : Tape) (f : Map) :=
  emit k b tape (write id initial f tape.flatten)

theorem sendTape.correct (ok : Legal k w b tape) (done : Complete k tape.flatten)
    (good : Rule k f) (lo : 0 ≤ i) (hi : i < k) :
    run (sendTape k b tape f) (b+i) = b+tape.length+f i := by
  unfold sendTape
  rw [emit.play ok (write.length _ _ _ _) lo hi,done.correct ok.all good lo hi]

theorem sendTape.merge (k b tape f g) :
    sendTape k b tape (both f g) =
    List.zipWith both (sendTape k b tape f) (sendTape k b tape g) := by
  unfold sendTape
  rw [write.combine,emit.merge _ _ _ (by simp [write.length])]

theorem CanShift.complete (ok : Legal k w b tape) (pos : 0 < k)
    (period : Period k m w) (tested : CanShift k b w tape) :
    Complete k tape.flatten := by
  apply Shifts.complete ok.all
  intro d lo hi
  obtain ⟨ds,mask,fit⟩ := tested d lo hi
  obtain ⟨vs,len,rfl⟩ := mask.encode ok pos period
  refine ⟨vs,len,?_⟩
  intro i u v
  have := fit i (by omega) v
  rw [emit.play ok len (by omega) v] at this
  omega

theorem canShift_iff (ok : Legal k w b tape) (pos : 0 < k) (period : Period k m w) :
    CanShift k b w tape ↔ Complete k tape.flatten := by
  refine ⟨CanShift.complete ok pos period,?_⟩
  intro done d lo hi
  refine ⟨sendTape k b tape (fun i => max 0 (i-d)),emit.masked ok period _,?_⟩
  have good : Rule k (fun i => max 0 (i-d)) := by
    constructor
    · intro i u v; omega
    intro i j u v t; omega
  exact fun i h l => sendTape.correct ok done good h l

theorem CanShift.lower (ok : Legal k w b tape) (pos : 0 < k) (period : Period k m w)
    (tested : CanShift k b w tape) :
    k*(k-1) ≤ 2*(tape.flatten.length : Int) := by
  have done := tested.complete ok pos period
  rw [← done.count ok.all (by omega)]
  have := price.bound id tape.flatten
  omega

open Booking (width best)

theorem sendTape.booking {m x : Nat} {z : Int} (pos : 0 < width m)
    (ok : Legal (width m) (even (width m)) b tape)
    (done : Complete (width m) tape.flatten) (good : Rule (width m) f)
    (lo : 0 ≤ i) (hi : i < width m) (start : (x : Int) = b+i+z*width m) :
    (best m ((sendTape (width m) b tape f).map bits) x : Int) =
    b+tape.length+f i+z*width m := by
  let ds := sendTape (width m) b tape f
  have legal : ∀ d ∈ ds, Date (width m) (even (width m)) d :=
    emit.valid ok (even.calendar (by omega)).waits _
  have again : (ds.map bits).map (issue m) = ds := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun d h => issue.bits pos (legal d h))).trans (List.map_id _)
  rw [← issue.best,again,start,(run.period legal).translate]
  unfold ds
  rw [sendTape.correct ok done good lo hi]

end Pinwheel.Collective.Catalan
