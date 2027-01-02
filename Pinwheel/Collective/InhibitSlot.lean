import Pinwheel.Collective.InhibitWiring

/-! One step uses the actual relay outputs, with no assumption on the collective answer. -/
namespace Pinwheel.Collective.Inhibit

open Program.StreamingReady Pipeline Cycle Sink

variable {ι : Type} {a t n j : Nat}
  {b : Board a ι} {g : Group ι} {s : States ι} {u : Command ι} {i : ι}

abbrev Counter (ι : Type) := ι → Nat

structure Ready (b : Board a ι) (g : Group ι) (t : Nat) (s : States ι) (r d : Counter ι) : Prop where
  relays : ∀ i ∈ g, On relay (b.r i).run t idle (r i)
  detectors : ∀ i ∈ g, On detector (b.d i).run t (point (s i)) (d i)

def creditR (u : Command ι) (s : States ι) (r : Counter ι) : Counter ι :=
  fun i => (listens u s i).toNat+r i

def creditD (g : Group ι) (u : Command ι) (s : States ι) (d : Counter ι) : Counter ι :=
  fun i => (muted (next g u s i)).toNat+d i

structure Seen (b : Board a ι) (g : Group ι) (t : Nat) (u : Command ι) (s : States ι) : Prop where
  relays : ∀ i ∈ g, ∀ j < 12, out (b.r i).run (t+j) = pulse (listens u s i) (speaks u i) j
  detectors : ∀ i ∈ g, ∀ j < 12, out (b.d i).run (t+j) = localTrace (s i) (next g u s i) j
  publicLine : ∀ j < 12, bus b g (t+j) = level g u s j

variable {r d : Counter ι}

theorem execute (z : Wired b g t u)
    (warm : Ready b g t s (creditR u s r) (creditD g u s d))
    (fr : ∀ i ∈ g, 0 < r i) (fd : ∀ i ∈ g, 0 < d i) :
    Ready b g (t+12) (next g u s) r d ∧ Seen b g t u s := by
  have R (i : ι) (key : i ∈ g) := realize (relay_table (listens u s i) (speaks u i))
    (fr i key) (warm.relays i key) (z.listen (s:=s) key (warm.detectors i key))
  have B := shared (b:=b) (g:=g) (t:=t) (s:=s) (u:=u) (fun i key => (R i key).2)
  have D (i : ι) (key : i ∈ g) := realize (detector_table (s i) (present g u s) (yes g u s)
    (other g u s) (u.drop i)) (fd i key) (warm.detectors i key) (z.compare B i key)
  exact ⟨⟨fun i key => (R i key).1,fun i key => (D i key).1⟩,fun i key => (R i key).2,fun i key => (D i key).2,B⟩

theorem Seen.answer (h : Seen b g t u s) : bus b g (t+4) = yes g u s := by
  rw [h.publicLine 4 (by decide),←resolved]
  simp [pulse,yes]

theorem Seen.refill (h : Seen b g t u s) : bus b g (t+5) = present g u s := by
  rw [h.publicLine 5 (by decide),←resolved]
  simp [pulse,present]

theorem Seen.negative (h : Seen b g t u s) : bus b g (t+6) = other g u s := by
  rw [h.publicLine 6 (by decide),←resolved]
  simp [pulse,other]

end Pinwheel.Collective.Inhibit
