import Pinwheel.Collective.CatalanJourney
import Pinwheel.Collective.BookingNet

/-! Recover the result of every prefix at each provider. -/
namespace Pinwheel.Collective.Catalan

open Synthesis

variable {f g w : Map} {k b i j r s z : Int} {n t : Nat}

open Booking (Day width step best joint port position)
open Program.StreamingReady Cycle Pipeline

/-- Only the last RX bit of a given symbol is needed.
Timing uses the local sender clock, starting at its preamble. -/
def listen {e q} {tx : Execution e q} (l : Ledger tx) (m L t size j i : Nat) :=
  ((l.record (t+size*position m L (j+1) i+size)).captured.getLast?).getD false

def recover (m x : Nat) (rx : Nat → Day) : Nat → Nat
  | 0 => x
  | j+1 => step m (recover m x rx j) (rx j)

variable {m x p : Nat} {days : List Day} {rx : Nat → Day}

theorem recover.eq (many : 2 ≤ m)
    (got : ∀ j, ∀ hj : j < days.length, ∀ i, i < m →
      rx j i = decide (best m (days.take j) x % width m = 2*i ∧ days[j] i))
    (a : Nat) (le : a ≤ days.length) :
    recover m x rx a = best m (days.take a) x := by
  induction a
  · simp [recover,best]
  rename_i a ih
  have atDay : a < days.length := le
  rw [recover,ih (by omega),List.take_succ_eq_append_getElem atDay,Booking.append]
  change Booking.step _ _ _ = Booking.step _ _ _
  unfold Booking.step Booking.enabled
  generalize val : best m (days.take a) x % width m = v
  have cap := Nat.mod_lt (best m (days.take a) x) (show 0 < width m by unfold width; omega)
  rw [val] at cap
  have small : v/2 < m := by unfold width at cap; omega
  rw [got a atDay _ small,val]
  by_cases odd : v%2 = 1
  · simp [odd]
  simp [show (v = 2*(v/2)) = True from eq_true (by omega)]

variable {h B out : Int} {u e D R a start L cap : Nat} {P Q : Program}
  {lo hi : Fin 256} {c : Profile} {guard : Execution u P} {ds : Columns p}
  {senders : Fin p → Execution e Q} {book : ∀ k, Ledger (senders k)}
  {bits : Fin p → List Bool} {lag : Fin p → Nat → Nat}
  {trip : List (Fin p → Map)}

variable (net : Booking.Network m D R a t start L x cap lo hi c guard ds senders book bits lag)

include net

theorem prefixAnswer (who : Fin p) (l : Nat) (le : l ≤ ds.length) :
    recover m x (listen (book who) m L t (Span.size (port lo hi))) l =
    best m ((ds.map joint).take l) x := by
  refine recover.eq net.layout.many ?_ _ (by simpa using le)
  intro j hj v hv
  have got := net.solve.2 who j (by simpa using hj) v hv
  unfold listen
  rw [got]
  simp

/-- A received prefix suffices. All subsequent participants and
dates are irrelevant to the reported answer for these legs. -/
theorem Route.report {block rest : Columns p} (plan : Route m h B b out trip block)
    (first : ds = block ++ rest) (who : Fin p) (size : B+h ≤ width m)
    (startLo : 0 ≤ i) (startHi : i < h) (phase : (x : Int) = b+i+z*width m) :
    let value := recover m x (listen (book who) m L t (Span.size (port lo hi))) block.length
    let arrival := (value : Int) - out - z*width m
    Path h trip i arrival ∧ ∀ y, Path h trip i y → arrival ≤ y := by
  have le : block.length ≤ ds.length := by simp [first]
  dsimp only
  rw [prefixAnswer net _ _ le,first,List.map_append,
    ← List.length_map (f := joint) (as := block),List.take_left]
  exact plan.optimum size startLo startHi phase

theorem completion (who : Fin p) :
    let value := recover m x (listen (book who) m L t (Span.size (port lo hi))) ds.length
    ∃ time, Feedback.Drain.Fell guard time ∧
      Booking.Within D (Booking.finish c a ds.length+1+Booking.latest m c cap)
        (time+value*c.gap) := by
  dsimp only
  rw [prefixAnswer net _ _ (Nat.le_refl _)]
  rw [List.take_of_length_le (by simp)]
  simpa using net.solve.1.time

omit net

theorem Route.split (plan : Route m h B b out trip ds) (l : Nat) :
    ∃ mid left right, ds = left ++ right ∧
      Route m h B b mid (trip.take l) left ∧ Route m h B mid out (trip.drop l) right := by
  induction plan generalizing l
  · exact ⟨_,[],[],rfl,by simp; exact .empty _,by simp; exact .empty _⟩
  rename_i b d n rows head tail offers layout route ih
  cases l
  · exact ⟨_,[],_,List.nil_append _ |>.symm,.empty _,.cons offers layout route⟩
  rename_i l
  obtain ⟨mid,left,right,cut,front,back⟩ := ih l
  refine ⟨_,_,_,?_,.cons offers layout front,back⟩
  rw [cut,List.append_assoc]

end Pinwheel.Collective.Catalan
