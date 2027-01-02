import Pinwheel.Collective.AlternateRig

/-! An owner streams an approval on each lane. One lane
carries a demand on each second symbol. The permissions here
are exactly the ordered thresholds used by the decision theorem. -/
namespace Pinwheel.Collective.Alternate

open Classical Pooling Strobe

variable {bus n k m j i t d : Nat} {s : Sheet n k m} {x : Source bus} {mode : Duty}
variable {b : Fin k} {a zero : Fin m}

def okAt (s : Sheet n k m) (b : Fin k) (a : Fin m) (j : Nat) :=
  ∃ lt : j < n, allow s ⟨j,lt⟩ b a

def askAt (s : Sheet n k m) (b : Fin k) (j : Nat) :=
  ∃ lt : j < n, need s ⟨j,lt⟩ b

structure Double (x : Source bus) (s : Sheet n k m) (b : Fin k) (a : Fin m) (t : Nat) : Prop where
  run : Served x fast t (2*(n+1))
  grant : ∀ j, j ≤ n → (x.data (2*j) ↔ okAt s b a j)
  ask : ∀ j, j ≤ n → (x.data (2*j+1) ↔ askAt s b j)

structure Single (x : Source bus) (s : Sheet n k m) (b : Fin k) (a : Fin m)
    (mode : Duty) (t : Nat) : Prop where
  run : Served x mode.cell t (n+1)
  grant : ∀ j, j ≤ n → (x.data j ↔ okAt s b a j)

def Coded (x : Source bus) (s : Sheet n k m) (b : Fin k) (a zero : Fin m) (t : Nat) :=
  if a = zero then Double x s b a t else ∃ mode, Single x s b a mode t

theorem Double.early (go : Double x s b a t) (le : j ≤ n) (small : d < 2) :
    released x 0 (t+2+8*j+d) ↔ okAt s b a j := by
  rw [show t+2+8*j+d = t+4*(2*j)+(d+2) by omega]
  exact (go.run.fast (by omega) (by omega) (by omega)).trans (go.grant j le)

theorem Double.late (go : Double x s b a t) (le : j ≤ n) (small : d < 2) :
    released x 0 (t+6+8*j+d) ↔ askAt s b j := by
  rw [show t+6+8*j+d = t+4*(2*j+1)+(d+2) by omega]
  exact (go.run.fast (by omega) (by omega) (by omega)).trans (go.ask j le)

theorem Single.data (go : Single x s b a mode t) (le : j ≤ n) (lo : 0 < d) (hi : d < 8) :
    released x 0 (t+8*j+d) ↔ okAt s b a j := by
  rw [(go.run.wave (Nat.lt_succ_of_le le) lo (by omega)).1,go.grant j le]
  simp [Nat.ne_of_lt hi]

theorem Coded.early (go : Coded x s b a zero t) (le : j ≤ n) (small : d < 2) :
    released x 0 (t+2+8*j+d) ↔ okAt s b a j := by
  unfold Coded at go
  split at go
  · exact go.early le small
  obtain ⟨m,tx⟩ := go
  rw [show t+2+8*j+d = t+8*j+(d+2) by omega]
  exact tx.data le (by omega) (by omega)

theorem Coded.after (go : Coded x s b a zero t) (gt : t+8*n+8 < i) :
    released x 0 i := by
  unfold Coded at go
  split at go
  · apply go.run.after _ 0
    rw [show Pipeline.Span.size fast = 4 by rfl]
    omega
  obtain ⟨m,tx⟩ := go
  apply tx.run.after _ 0
  rw [Duty.size]
  omega

end Pinwheel.Collective.Alternate
