import Pinwheel.Collective.Expansion

/-! Three represented phases and symbols of length four.
Compute all three trajectories in parallel. Once two phases
coalesce they cannot be separated by later symbols. -/
namespace Pinwheel.Collective.Ternary

open Cycle

abbrev Triple := Nat × Nat × Nat
abbrev Digit := Fin 3

def origin : Triple := (0, 4, 8)

def run (s : Triple) (w : List Bool) : Triple :=
  let f := act 9 (waveform 3 w)
  (f s.1, f s.2.1, f s.2.2)

def separate (s : Triple) : Bool := s.1 != s.2.1 && s.2.1 != s.2.2 && s.2.2 != s.1

def layer : Nat → List Triple
  | 0 => [origin]
  | n+1 => (((layer n).flatMap fun s => [run s [false], run s [true]]).filter separate).eraseDups

def allowed (a b c : Digit) :=
  (decide (b < a)).toNat + (decide (c < b)).toNat + (decide (a < c)).toNat ≤ 1
deriving Decidable

def target (a b c : Digit) : Triple := (4*a.val, 4*b.val, 4*c.val)

def Complete (n : Nat) : Prop :=
  ∀ a b c, allowed a b c → ∃ w, w.length = n ∧ run origin w = target a b c

theorem composition (s : Triple) (x y : List Bool) :
    run s (x ++ y) = run (run s x) y := by
  simp [run, waveform, List.flatMap_append, Cycle.append]

private theorem distinct (s : Triple) (w : List Bool) (live : separate (run s w)) : separate s := by
  obtain ⟨x, y, z⟩ := s
  simp [separate, run] at live ⊢
  exact ⟨⟨fun eq => live.1.1 (by rw [eq]), fun eq => live.1.2 (by rw [eq])⟩,
    fun eq => live.2 (by rw [eq])⟩

private theorem coverage {s : Triple} {n : Nat} (atN : s ∈ layer n)
    (w : List Bool) (live : separate (run s w)) : run s w ∈ layer (n+w.length) := by
  induction w generalizing s n
  · exact atN
  rename_i b w ih
  rw [show b :: w = [b] ++ w by rfl, composition] at live ⊢
  rw [List.length_append, List.length_singleton, show n + (1+w.length) = n+1+w.length by omega]
  apply ih _ live
  rw [layer, List.mem_eraseDups]
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s, atN, ?_⟩, distinct _ _ live⟩
  cases b <;> simp

theorem rotate (w : List Bool) :
    run origin (false :: w) =
    let z := run origin w
    (z.2.2, z.1, z.2.1) := by
  rw [show false :: w = [false] ++ w by rfl, composition]
  rfl

private theorem permute {a b c : Digit} (h : allowed a b c) : allowed b c a := by
  unfold allowed at h ⊢
  omega

theorem grow {n : Nat} (all : Complete n) : Complete (n+1) := by
  intro a b c h
  obtain ⟨w, len, image⟩ := all b c a (permute h)
  refine ⟨false :: w, by simp [len], ?_⟩
  rw [rotate, image]
  rfl

private theorem extend {n : Nat} (h : Complete n) (more : Nat) : Complete (n+more) := by
  induction more
  · exact h
  rename_i k ih
  exact grow ih

private theorem at16 {n : Nat} (all : Complete n) (le : n ≤ 16) : origin ∈ layer 16 := by
  have full := extend all (16-n)
  rw [Nat.add_sub_of_le le] at full
  obtain ⟨w, len, id⟩ := full 0 1 2 (by decide)
  change run origin w = origin at id
  have mem := coverage (s := origin) (n := 0) (by simp [layer]) w
    (by rw [id]; decide)
  simpa [len, id] using mem

def Leading (n : Nat) : Prop :=
  ∀ a b c, allowed a b c → ∃ w, w.length+1 = n ∧ run origin (false :: w) = target a b c

theorem remove {n : Nat} (all : Leading n) : Complete (n-1) := by
  intro a b c h
  obtain ⟨w, len, eq⟩ := all c a b (permute (permute h))
  refine ⟨w, by omega, ?_⟩
  rw [rotate] at eq
  exact congrArg (fun s : Triple => (s.2.1, s.2.2, s.1)) eq

set_option maxRecDepth 20000 in
private theorem missing : origin ∉ layer 16 := by
  decide +kernel

theorem minimum {n : Nat} (all : Complete n) : 17 ≤ n :=
  Nat.le_of_not_gt fun lt => missing (at16 all (by omega))

theorem minimum_leading {n : Nat} (all : Leading n) : 18 ≤ n := by
  have := minimum (remove all)
  omega

end Pinwheel.Collective.Ternary
