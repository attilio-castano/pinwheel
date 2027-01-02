import Pinwheel.Collective.InhibitClear

/-! A simultaneous step on any graph of banks with one incoming data bus each. -/
namespace Pinwheel.Collective.Banks

open Inhibit Cycle Sink

variable {κ ι : Type} {a t n j : Nat} {g : Group ι} {wire : κ → κ}
  {b : κ → Board a ι} {s : κ → States ι} {u : κ → Command ι} {k : κ} {i : ι}
  {r d : κ → Counter ι} {w v : List (κ → Command ι)}

abbrev Ports (a : Nat) (κ ι : Type) := κ → Board a ι
abbrev Wave (κ ι : Type) := κ → Command ι
abbrev Config (κ ι : Type) := κ → States ι
abbrev Bill (κ ι : Type) := κ → Counter ι

def advance (wire : κ → κ) (g : Group ι) (u : Wave κ ι) (s : Config κ ι) : Config κ ι :=
  fun k i => update (s k i) (present g (u (wire k)) (s (wire k)))
    (yes g (u (wire k)) (s (wire k))) ((u k).drop i)

def LinkedAt (b : Ports a κ ι) (wire : κ → κ) (g : Group ι) (t : Nat) (u : Wave κ ι) :=
  ∀ k, Linked (b k) g t (u k) (bus (b (wire k)) g)

def Aligned (b : Ports a κ ι) (g : Group ι) (t : Nat)
    (s : Config κ ι) (r d : Bill κ ι) :=
  ∀ k, Ready (b k) g t (s k) (r k) (d k)

def Public (b : Ports a κ ι) (g : Group ι) (t : Nat) (u : Wave κ ι) (s : Config κ ι) :=
  ∀ k, ∀ j < 12, bus (b k) g (t+j) = level g (u k) (s k) j

def debit (p : Config κ ι) (d : Bill κ ι) : Bill κ ι :=
  fun k i => (muted (p k i)).toNat+d k i

def funded (g : Group ι) (r : Bill κ ι) := ∀ k, ∀ i ∈ g, 0 < r k i

theorem tick (z : LinkedAt b wire g t u)
    (warm : Aligned b g t s (fun k => creditR (u k) (s k) (r k)) (debit (advance wire g u s) d))
    (fr : funded g r) (fd : funded g d) :
    Aligned b g (t+12) (advance wire g u s) r d ∧ Public b g t u s := by
  have R (k : κ) (i : ι) (h : i ∈ g) := realize
    (relay_table (listens (u k) (s k) i) (speaks (u k) i)) (fr k i h)
    ((warm k).relays i h) ((z k).listen (s:=s k) h ((warm k).detectors i h))
  have B : Public b g t u s := fun k => shared (fun i h => (R k i h).2)
  refine ⟨?_,B⟩
  intro k
  refine ⟨fun i h => (R k i h).1,?_⟩
  intro i h
  let p := wire k
  have check := detector_table (s k i) (present g (u p) (s p))
    (yes g (u p) (s p)) (other g (u p) (s p)) ((u k).drop i)
  exact (realize check (fd k i h) ((warm k).detectors i h) ((z k).compare (B p) i h)).1

theorem Public.answer (h : Public b g t u s) (k : κ) :
    bus (b k) g (t+4) = yes g (u k) (s k) := by
  rw [h k 4 (by decide),←resolved]
  simp [pulse,yes]

end Pinwheel.Collective.Banks
