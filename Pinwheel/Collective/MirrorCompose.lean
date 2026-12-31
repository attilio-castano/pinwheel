import Pinwheel.Collective.MirrorPanel

/-! Local contracts imply all dates, awards and deficit for an
arbitrary positive-depth or empty panel. -/
namespace Pinwheel.Collective.Mirror

open Classical Program.StreamingReady Pipeline Skew Ordinal Allocation
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k s l w a e : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Allocation.Stream}
variable {v : Fin 3} {lag : Lag} {x y : Line}
variable {b : Bid} {u₁ : Hall.Job} {bit full : Bool}
variable {src back : Taps}
variable {row : Row bus}
variable {xs : List (Row bus)} {lossChip : Chip bus} {ts : List Nat}

theorem start (link : Wired full n lossChip [] src t m)
    (data : Transport src t m z) (tail : Tail n d z) (room : Space (bus := bus) [] z n d m) :
    Outcome full lossChip [] z t n d [] := by
  have fit := room.final
  have bell : Alarm lossChip.run (t+12*n) d :=
    Monitor.measure link data tail (by simp [Hall.capacity,book,Hall.agenda,jobs] at fit; exact fit)
  refine ⟨?_,fun _ => rfl,trivial,.nil _,Nat.zero_le _,?_⟩
  · simpa [startLoss,Hall.loss,book,Hall.agenda,jobs]
  intro lag j i lo hi
  simp [feedback,clear,Hall.head]

theorem extend (sent : Sent row full z t n m d)
    (back : Back row (feedback xs) t n m (n+2*xs.length))
    (room : 3*n+2*(row::xs).length+1 ≤ m)
    (done : Outcome full lossChip xs ((row.bids n).out z) (t+12) n
      (d+Allocation.short (row.bids n) z n) ts) :
    ∃ out, Outcome full lossChip (row::xs) z t n d out := by
  rw [List.length_cons] at room
  have ready := done.ready
  rw [show startBack (t+12) n xs.length = origin t (n+2*xs.length)+6 by
    unfold startBack origin
    omega] at ready
  obtain ⟨j,rank,answer⟩ := back.answer sent ready done.le (by omega) (by omega)
  refine ⟨_::ts,?_,?_,⟨⟨j,answer⟩,done.heard⟩,.step rank done.series,answer.le,?_⟩
  · rw [show book n (row::xs) = row.bids n :: book n xs from rfl,Hall.loss,← Nat.add_assoc]
    rw [show startLoss t n (row::xs).length = startLoss (t+12) n xs.length by
      unfold startLoss
      rw [List.length_cons]
      omega]
    exact done.loss
  · intro yes
    change row.readout t n :: measured (t+12) n xs =
      clip n ((row.bids n).win z) :: awards n ((row.bids n).out z) (book n xs)
    rw [sent.awards yes,done.paid yes]
  rw [show startBack t n (row::xs).length = origin t (n+2*xs.length)+6+12 by
    unfold startBack origin
    rw [List.length_cons]
    omega]
  exact answer.output

theorem Wired.run (link : Wired full n lossChip xs src t m)
    (data : Transport src t m z) (tail : Tail n d z) (room : Space xs z n d m) :
    ∃ ts, Outcome full lossChip xs z t n d ts := by
  induction xs generalizing t m d z src
  · exact ⟨_,start link data tail room⟩
  rename_i a xs ih
  obtain ⟨front,back,rest⟩ := link
  have budget := room.forward
  rw [cap,List.length_cons] at budget
  have sent := front.sendOn data tail (by omega)
  obtain ⟨ts,result⟩ := ih rest sent.flow (tail.pass (b := a.bids n) (a.job.tail n)) room.rest
  exact extend sent back room.backward result

end Pinwheel.Collective.Mirror
