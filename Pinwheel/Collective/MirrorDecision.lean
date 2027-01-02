import Pinwheel.Collective.MirrorCompose

/-! All marginal queries and the optimum from the measured
outputs. Each proof uses the response actually observed. -/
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

def marks (n : Nat) (xs : List (Row bus)) (ts : List Nat) := Hall.read n (jobs xs) ts

structure Decision (full : Bool) (meter : Chip bus) (xs : List (Row bus))
    (z : Allocation.Stream) (t n : Nat) (ts : List Nat) : Prop where
  program : Hall.Series n z (jobs xs) (prefs xs) ts
  ordered : Hall.Deadlines (jobs xs)
  alarms : Heard n xs t ts
  shortage : Alarm meter.run (startLoss t n xs.length) (Hall.loss n z (book n xs))
  exactLoss : Hall.Deficiency n z (book n xs) (Hall.loss n z (book n xs))
  maximum : full → Hall.Optimal n z (book n xs) (measured t n xs)
  chosen : ∃ p w, Hall.Mark (book n xs) (marks n xs ts) p w ∧
    Hall.Tight n z (book n xs) p w ∧ ∀ tag q v,
      Hall.Mark (book n xs) tag q v → Hall.Tight n z (book n xs) q v →
      Hall.Closer (prefs xs) (marks n xs ts) tag

variable {ds : List Nat}

theorem Heard.unique (a : Heard n xs t ts) (b : Heard n xs t ds) : ts = ds := by
  induction xs generalizing ts ds t
  · cases ts <;> cases ds <;> first | rfl | contradiction
  rename_i row xs ih
  cases ts <;> cases ds <;> first | rfl | contradiction | skip
  obtain ⟨⟨_,left⟩,a⟩ := a
  obtain ⟨⟨_,right⟩,b⟩ := b
  rw [uniqueAlarm left.reply right.reply,ih a b]

theorem Wired.decide (link : Wired full n lossChip xs src t m) (pos : 0 < n)
    (data : Transport src t m z) (tail : Tail n 0 z) (ord : Hall.Deadlines (jobs xs))
    (forward : 2*n + Hall.capacity (book n xs) + xs.length ≤ m)
    (backward : 3*n + 2*xs.length + 1 ≤ m) :
    ∃ ts, Decision full lossChip xs z t n ts ∧ ∀ ds, Heard n xs t ds → ds = ts := by
  obtain ⟨ts,out⟩ := link.run data tail (space pos forward backward)
  have best := (ord.ordered n).maximum z
  refine ⟨ts,⟨out.series,ord,out.heard,?_,best.2,?_,out.series.priority ord⟩,
    fun _ other => other.unique out.heard⟩
  · simpa only [Nat.zero_add] using out.loss
  intro yes
  rw [out.paid yes]
  exact best.1

theorem Decision.common (ok : Decision full lossChip xs z t n ts)
    (uniform : prefs xs = List.replicate xs.length bit) :
    ∃ p w, Hall.Sweep bit n z (book n xs) (marks n xs ts) p w := by
  obtain ⟨p,w,s,_⟩ := (ok.program.uniform (bit := bit)
    (by simpa only [jobs,List.length_map] using uniform)).decode ok.ordered
  exact ⟨p,w,s⟩

theorem Decision.upper (ok : Decision full lossChip xs z t n ts)
    (upper : prefs xs = List.replicate xs.length true) :
    (∀ i bs, Hall.Raise (book n xs) i bs →
      Hall.Paid (marks n xs ts) i (Hall.loss n z (book n xs)) (Hall.loss n z bs)) ∧
    ∃ p w, Hall.Mark (book n xs) (marks n xs ts) p w ∧
      ∀ i y, Hall.Offer n i y z →
        Hall.Saved p i (Hall.loss n y (book n xs)) (Hall.loss n z (book n xs)) := by
  obtain ⟨p,w,s⟩ := ok.common upper
  have order := ok.ordered.ordered n
  exact ⟨fun _ _ => s.raise order, p,w,s.marked,fun _ _ => s.withdraw order⟩

theorem Decision.lower (ok : Decision full lossChip xs z t n ts)
    (lower : prefs xs = List.replicate xs.length false) :
    (∀ i bs, Hall.Raise bs i (book n xs) →
      Hall.Paid (marks n xs ts) i (Hall.loss n z bs) (Hall.loss n z (book n xs))) ∧
    ∃ p w, Hall.Mark (book n xs) (marks n xs ts) p w ∧
      ∀ i y, Hall.Offer n i z y →
        Hall.Saved p i (Hall.loss n z (book n xs)) (Hall.loss n y (book n xs)) := by
  obtain ⟨p,w,s⟩ := ok.common lower
  have order := ok.ordered.ordered n
  exact ⟨fun _ _ => s.lower order, p,w,s.marked,fun _ _ => s.offer order⟩

end Pinwheel.Collective.Mirror
