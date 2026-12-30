import Pinwheel.Collective.PulseFilter

/-! Stream and timing specification of one stage. The gap before
the drain is arbitrary, so one stage can start emptying four
ticks after its predecessor. -/
namespace Pinwheel.Collective.Filter

abbrev Word := Nat → Bool

def total (x : Word) : Nat → Nat
  | 0 => 0
  | n+1 => total x n + (x n).toNat

def heldFor (x : Word) (t : Nat) (j : Nat) (b : Word) :=
  x (t+4*j) = b j ∧ x (t+4*j+1) = b j

def slots (x : Word) (t n : Nat) (b : Word) :=
  ∀ j, j < n → heldFor x t j b

def line (x : Word) (t n : Nat) (b : Word) :=
  slots x t n b ∧ ∀ j, j < n → x (t+4*j+2) = false ∧ x (t+4*j+3) = false

variable {a t k i j m n e u : Nat} {h : Node a} {x : Word} {b : Bool}

def input (h : Node a) (t : Nat) (b : Bool) :=
  sense h t = b ∧ sense h (t+1) = b ∧
  sense h (t+2) = false ∧ sense h (t+3) = false

theorem cell (ok : Armed h t (b.toNat + (n+1))) (data : input h t b) :
    out h (t+4) = b ∧ out h (t+5) = b ∧ Armed h (t+4) (n+1) := by
  obtain ⟨p,q,r,s⟩ := data
  cases b
  · have start : Armed h t (n+1) := by simpa using ok
    have next := miss (miss start p) q
    have after : Armed h (t+3) (n+1) := miss next r
    exact ⟨off next, off after, miss after s⟩
  rw [show true.toNat+(n+1) = n+2 by simp; omega] at ok
  have start := ok
  exact (hit start p).2

theorem series (ok : Armed h t (total x k + (n+1))) (data : line (sense h) t k x) :
    slots (out h) (t+4) k x ∧ Armed h (t+4*k) (n+1) := by
  induction k generalizing n
  · exact ⟨fun j bound => by omega, by simpa [total] using ok⟩
  rename_i k ih
  have pre : line (sense h) t k x := ⟨fun j b => data.1 j (by omega), fun j b => data.2 j (by omega)⟩
  rw [total, Nat.add_assoc, ← Nat.add_assoc (x k).toNat] at ok
  obtain ⟨early, stage⟩ := ih ok pre
  have part : input h (t+4*k) (x k) := ⟨(data.1 _ (Nat.lt_succ_self k)).1,
    (data.1 _ (Nat.lt_succ_self k)).2, data.2 _ (Nat.lt_succ_self k)⟩
  rw [Nat.add_assoc (x k).toNat] at stage
  obtain ⟨on1, on2, next⟩ := cell stage part
  rw [show t+4*(k+1) = t+4*k+4 by omega]
  refine ⟨?_, next⟩
  intro j hj
  by_cases eq : j = k
  · subst j; unfold heldFor; rw [show t+4+4*k = t+4*k+4 by omega]; exact ⟨on1,on2⟩
  exact early _ (by omega)

def Train (s : Word) (b e u : Nat) :=
  (∀ i, b ≤ i → i < e → s i = false) ∧ (∀ i, e+4*i ≤ u → s (e+4*i))

def Active (s : Word) (t k e u : Nat) (x : Word) :=
  line s t k x ∧ Train s (t+4*k) e u

theorem stage (ok : Armed h t (total x k + (n+1))) (data : Active (sense h) t k e u x)
    (space : t+4*k ≤ e) (room : e+4*(n+1) ≤ u) (guarded : Quiet h (e+4*(n+1)+1) u) :
    slots (out h) (t+4) k x ∧ Train (out h) (t+4*k+2) (e+4) u ∧ Fell h (e+4*(n+1)) := by
  obtain ⟨visible, ready⟩ := series ok data.1
  have pause (j : Nat) (lo : t+4*k ≤ j) (hi : j ≤ e) : Armed h j (n+1) :=
    waitUntil ready lo fun i a b => data.2.1 i a (by omega)
  obtain ⟨endLow, stop, pulses⟩ := drain (pause e space (Nat.le_refl _))
    (fun i hi => data.2.2 i (by omega)) guarded
  refine ⟨visible, ⟨?_, pulses⟩, stop⟩
  intro i lo hi
  by_cases same : i = e+3
  · rwa [same]
  rw [show i = i-2+2 by omega]
  exact off (pause _ (by omega) (by omega))

end Pinwheel.Collective.Filter
