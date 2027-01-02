import Pinwheel.Collective.BookingWire
import Pinwheel.Collective.Span

/-! Link accepted TX bits to every drive in a symbol, and each
released return pulse to a real RX bit. The clock relation is
the one used in the Bank replay. -/
namespace Pinwheel.Collective.Booking

open Program.StreamingReady Cycle Pipeline Comparison

def port (lo hi : Fin 256) : Cell :=
  {lowDuration := lo, highDuration := hi, transmit := true,
   receive := true, txEnableMode := true}

def drive (h : Execution b p) (r t : Nat) := !(h.state (t/r)).pins.enabled[0]

def position (m lead j i : Nat) := lead + m*j + (m-1-i)

variable {b a m i j t r s D n L : Nat} {p : Program} {h : Execution b p}
variable {lo hi : Fin 256} {last bit : Bool} {c : Profile}
variable {l : Ledger h} {xs prior : List Bool}

private theorem together (i j : Nat) (x : Pins) :
    List.replicate i x ++ List.replicate j x = List.replicate (i+j) x := by
  induction i
  · simp
  rename_i i ih
  simp only [List.replicate_succ, List.cons_append, ih, Nat.succ_add]

private theorem serial (lo hi : Fin 256) (last bit : Bool) :
    Span.pins (port lo hi) last bit =
      List.replicate (Span.size (port lo hi) - 1) (level bit) ++ [({} : Pins)] := by
  have a : ∀ high, (port lo hi).dataPins high last bit = level bit := by
    intro high
    cases high <;> cases bit <;> cases last <;> simp [port, Program.Streaming.Cell.dataPins,
      Program.Streaming.Cell.basePins, level, sink]
  have b : (port lo hi).basePins false last = {} := by
    cases last <;> simp [port, Program.Streaming.Cell.basePins]
  rw [Span.pins, a, a, b, together]
  congr 2
  unfold Span.size
  omega

theorem emitted (e : Emits h (t+1) (Span.pins (port lo hi) last bit))
    (start : t < i) (endAt : i ≤ t+Span.size (port lo hi)) :
    (h.state i).pins = if i < t+Span.size (port lo hi) then level bit else {} := by
  rw [serial] at e
  have pin := e.get (i-(t+1)) (by simp only [List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]; omega)
  rw [show t+1+(i-(t+1)) = i by omega] at pin
  rw [pin]
  split
  · rw [List.getElem_append_left (by rw [List.length_replicate]; omega), List.getElem_replicate]
  rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
  simp

theorem drive_interval (e : Emits h (t+1) (Span.pins (port lo hi) last bit))
    (rate : r = 1 ∨ r = 2) (size : r*Span.size (port lo hi) = 2*s) :
    Symbol s r (r*t+s) bit (drive h r) := by
  constructor
  · intro u start endAt
    have lower : t < u/r := by rcases rate with rfl|rfl <;> omega
    have upper : u/r < t+Span.size (port lo hi) := by rcases rate with rfl|rfl <;> omega
    rw [drive, emitted e lower (Nat.le_of_lt upper), if_pos upper]
    cases bit <;> rfl
  intro u start endAt
  have pos : 0 < Span.size (port lo hi) := by unfold Span.size; omega
  have edge : u/r = t+Span.size (port lo hi) := by rcases rate with rfl|rfl <;> omega
  rw [drive, emitted e (by omega) (by omega), if_neg (by omega)]
  rfl

/-- Raw sample number on the sender, in its own clock. -/
def sample (r t : Nat) := t+(2-r)

theorem captured (run : Span.Transfer l (port lo hi) t xs 0 prior)
    (fit : i < xs.length) (rate : r = 1 ∨ r = 2) (low : lo.val+r = 3) :
    let u := t+Span.size (port lo hi)*i
    (l.record (u+Span.size (port lo hi))).captured =
      (l.record u).captured ++ [(h.input (sample r u)).rawInputs[0]] := by
  dsimp only
  rw [run.input i fit]
  let u := t+Span.size (port lo hi)*i
  have align : u+1+lo.val = sample r u+2 := by unfold sample; omega
  change _ ++ [(h.state (u+1+lo.val)).samplerSecond[0]] = _
  rw [align, sampling]

theorem captureTime (rate : r = 1 ∨ r = 2) (t) :
    r*sample r t + (r-1) = r*t+1 := by
  unfold sample
  rcases rate with rfl|rfl <;> omega

theorem date_size (cfg : Layout m D c) : duration c = 2*c.gap*m := by
  have eq : width m + 1 = 2*m := by have := cfg.many; unfold width; omega
  rw [duration, cfg.stride, ← Nat.succ_mul, Nat.succ_eq_add_one, eq, Nat.mul_right_comm]

theorem location (cfg : Layout m D c) (ok : i < m) (size : r*n = 2*c.gap)
    (offset : r*(t+n*L) = a) (j : Nat) :
    r*(t+n*position m L j i) + c.gap = center m c (finish c a j) i := by
  have eq : slot m (2*i) = (m-1-i)*2+1 := by unfold slot width; omega
  unfold position center finish stamp
  rw [eq, date_size cfg, Nat.succ_mul ((m-1-i)*2), Nat.mul_assoc (m-1-i) 2, Nat.mul_comm (m-1-i)]
  rw [Nat.mul_add r, ← Nat.mul_assoc, size, Nat.mul_add (2*c.gap), Nat.mul_add (2*c.gap),
    ← Nat.mul_assoc (2*c.gap) m j, Nat.mul_comm _ j]
  rw [Nat.mul_add, ← Nat.mul_assoc, size] at offset
  omega

theorem sends {d : Day} (cfg : Layout m D c) (rate : r = 1 ∨ r = 2)
    (run : Span.Transfer l (port lo hi) t xs 0 prior)
    (size : r*Span.size (port lo hi) = 2*c.gap)
    (offset : r*(t+Span.size (port lo hi)*L) = a)
    (encoded : ∀ i, i < m → xs[position m L j i]? = some (d i)) :
    Sends m r c (finish c a j) d (drive h r) := by
  intro i ok
  have eq := encoded i ok
  obtain ⟨fit,value⟩ := List.getElem?_eq_some_iff.mp eq
  have enough := drive_interval (run.output _ fit) rate size
  rw [location cfg ok size offset, value] at enough
  exact enough

theorem following (cfg : Layout m D c) (ok : i < m) (size : r*n = 2*c.gap)
    (offset : r*(t+n*L) = a) (j : Nat) :
    r*(t+n*position m L (j+1) i) = center m c (finish c a j) i + c.stride := by
  have eq := location cfg ok size offset (j+1)
  have moved : finish c a (j+1) = finish c a j + duration c := by
    unfold finish; rw [Nat.succ_mul]; omega
  rw [moved] at eq
  unfold center stamp duration at *
  omega

theorem choice {b' k : Nat} {q : Program} {u : Execution b' q} {d : Day}
    (cfg : Layout m D c) (ok : i < m) (rate : r = 1 ∨ r = 2)
    (run : Span.Transfer l (port lo hi) t xs 0 prior)
    (size : r*Span.size (port lo hi) = 2*c.gap) (low : lo.val+r = 3)
    (offset : r*(t+Span.size (port lo hi)*L) = a)
    (fit : position m L (j+1) i < xs.length)
    (reply : Replies m D c u (finish c a j) k d)
    (connected : ∀ z, ∃ g, D+g < c.gap ∧
      (h.input z).rawInputs[0] = !(u.state (r*z+(r-1)-g)).pins.enabled[0]) :
    let z := t+Span.size (port lo hi)*position m L (j+1) i
    (l.record (z+Span.size (port lo hi))).captured =
      (l.record z).captured ++ [decide (k = 2*i ∧ d i)] := by
  dsimp only
  let z := t+Span.size (port lo hi)*position m L (j+1) i
  obtain ⟨g,margin,link⟩ := connected (sample r z)
  unfold z at link
  rw [captured run fit rate low, link, captureTime rate, following cfg ok size offset]
  have room : c.gap < c.stride := by unfold Profile.gap Profile.stride; omega
  have answer := reply i ok g (center m c (finish c a j) i+c.stride+1-g) (by unfold center; omega) margin
  rw [answer]
  split <;> simp_all [held]

theorem Echo.lookup {x : Nat} {ds : List Day} (out : Echo m D c h a x ds)
    (ok : j < ds.length) : Replies m D c h (finish c a j)
      (best m (ds.take j) x % width m) ds[j] := by
  induction ds generalizing a x j
  · simp at ok
  rename_i d ds ih
  obtain ⟨now,later⟩ := out
  cases j
  · simpa [finish, best] using now
  rename_i j
  have got := ih later (j := j) (by simpa using ok)
  have eq : finish c a (j+1) = finish c (a+duration c) j := by
    unfold finish; rw [Nat.succ_mul]; omega
  simpa [eq,cons] using got

end Pinwheel.Collective.Booking
