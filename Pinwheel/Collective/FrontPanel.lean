import Pinwheel.Collective.FrontSparse

/-! Finite certificates for a change of coordinates, using just one identity program. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

variable {P Q : Map} {u : Nat}

def place (k h : Int) (row : List Int) : Map :=
  fun i => row[(i%h).toNat]?.getD 0+(i/h)*k

def check (h : Int) (pred : Int → Bool) :=
  (List.range h.toNat).all (fun i => pred i)

def calendar (u : Nat) (code : List Nat) :=
  code.map (fun d => issue u d.testBit)

theorem check.apply {f : Int → Bool} (ok : check h f) (lo : 0 ≤ i) (hi : i < h) : f i := by
  have := List.all_eq_true.mp ok i.toNat (List.mem_range.mpr (by omega))
  simpa [Int.toNat_of_nonneg lo] using this

theorem place.turn (pos : 0 < h) (k row) : Period h k (place k h row) := by
  intro i
  unfold place
  rw [Int.add_emod_right,Int.add_ediv_of_dvd_right (Int.dvd_refl _),Int.ediv_self (by omega),
    Int.add_mul,Int.one_mul]; omega

theorem place.valid {row : List Int} (pos : 0 < h)
    (test : check h fun i => decide (place k h row i < place k h row (i+1))) :
    Placement k h (place k h row) := by
  have rep := place.turn pos k row
  refine ⟨pos,?_,rep⟩
  intro i
  obtain ⟨a,lo,hi⟩ := window pos 0 i
  have := of_decide_eq_true (check.apply test (i := i-a*h) (by omega) (by omega))
  rw [show i-a*h+1 = i+1-a*h by omega, rep.retreat,rep.retreat] at this; omega

theorem certificate (positive : 0 < Booking.width u)
    (src : Placement (Booking.width u) h P) (dst : Placement (Booking.width u) h Q)
    (code : List Nat) (test : check h fun i => decide
      (run (calendar u code) (P i) = Q i ∧ Q (min (h-1) (i+B)) ≤ P i+code.length)) :
    Universal (Booking.width u) h B P Q (even (Booking.width u)) code.length := by
  have day : ∀ d ∈ calendar u code, Date (Booking.width u) (even (Booking.width u)) d := by
    intro d mem
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    exact issue.valid positive _
  have cal := even.calendar (by omega : 0 < (Booking.width u : Int))
  apply src.all dst cal
  · apply Carries.room src dst cal
    refine ⟨_,by simp [calendar],day,src.cover dst day ?_⟩
    intro i lo hi; exact (of_decide_eq_true (check.apply test lo hi)).1
  constructor
  intro i lo hi; exact (of_decide_eq_true (check.apply test lo hi)).2

def plus (P : Map) (z : Int) : Map := fun i => P i+z

theorem Placement.plus (src : Placement k h P) (z) : Placement k h (Front.plus P z) := by
  refine ⟨src.labels,?_,?_⟩
  · intro i; unfold Front.plus; have := src.step i; omega
  intro i; unfold Front.plus; rw [src.turn]; omega

theorem Universal.plus (a : Universal k h B P Q w n) (z) :
    Universal k h B (Front.plus P (z*k)) (Front.plus Q (z*k)) w n := by
  intro f o
  obtain ⟨days,len,valid,work⟩ := a f o
  refine ⟨days,len,valid,?_⟩
  intro i lo hi; unfold Front.plus; rw [(run.period valid).translate,work i lo hi]

end Pinwheel.Collective.Front
