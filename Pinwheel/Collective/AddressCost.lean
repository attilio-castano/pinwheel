import Pinwheel.Collective.AddressWheel

/-! A lower bound even for hidden transitions. Each solid source
can account for only one falling edge of the resolved slot samples. -/
namespace Pinwheel.Collective.Address

open Classical Program.StreamingReady Pipeline Skew Team
open Strobe hiding hits
open Options (hits)
open Allocation (quietPin together)
variable {bus f t i j k m n q r s d a b e : Nat}
variable {p : Program} {h : Execution bus p}
variable {u : Fin 256} {v : Fin 3} {lag : Lag} {x y z : Line}

def falling (x : Line) : Line := fun j => ¬x j ∧ (j = 0 ∨ x (j-1))

def sample (x : Line) (u : Fin 256) (e j : Nat) := x (after u e j+6)

def resolv (xs : List Line) : Line := fun i => ∀ x ∈ xs, x i

def Solid (x : Line) := ∃ a b, Mirror.Blocked x a b

variable {xs : List Line}

theorem ordered (lag : Lag) (u : Fin 256) (e : Nat) (le : i ≤ j) :
    lag.tick (after u e i+6) ≤ lag.tick (after u e j+6) := by
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact Nat.le_refl _
  have := lag.now (after u e i+6)
  have := lag.prior (after u e j+6)
  have g := gap u e lt
  unfold stride at g
  omega

theorem Solid.single (bar : Solid x) (u : Fin 256) (e : Nat)
    (first : falling (sample x u e) i) (second : falling (sample x u e) j) : j ≤ i := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨a,b,lag,drive⟩ := bar
  obtain ⟨off,zero|above⟩ := second
  · omega
  have early := first.1
  rw [sample,drive] at early above off
  have := ordered lag u e (show i ≤ j-1 by omega)
  have := ordered lag u e (show j-1 ≤ j by omega)
  omega

theorem Solid.one (bar : Solid x) (u : Fin 256) (e n : Nat) :
    hits (falling (sample x u e)) n ≤ 1 := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨i,_,a,one⟩ := Ordinal.reach (n := n) (z := falling (sample x u e)) (q := 1) (by decide) (by omega)
  obtain ⟨j,_,b,two⟩ := Ordinal.reach (n := n) (z := falling (sample x u e)) (q := 2) (by decide) (by omega)
  have eq := Nat.le_antisymm (bar.single u e b a) (bar.single u e a b)
  subst i
  omega

theorem join (same : ∀ i, i < n → (z i ↔ x i ∧ y i)) :
    hits (falling z) n ≤ hits (falling x) n + hits (falling y) n := by
  induction n
  · exact Nat.le_refl 0
  rename_i n ih
  have earlier := ih (fun i lt => same _ (by omega))
  have split : falling z n → falling x n ∨ falling y n := by
    rintro ⟨no,pre⟩
    rw [same n (by omega)] at no
    have was : n = 0 ∨ x (n-1) ∧ y (n-1) := by
      rcases pre with eq|hi
      · exact .inl eq
      exact .inr ((same _ (by omega)).mp hi)
    unfold falling
    grind
  rw [hits,hits,hits,Pooling.bit,Pooling.bit,Pooling.bit]
  split <;> split <;> split <;> grind

theorem free (always : ∀ i, i < n → z i) : hits (falling z) n = 0 := by
  induction n
  · rfl
  rename_i n ih
  rw [hits,ih (fun i lt => always _ (by omega)), Pooling.bit,
    if_neg (fun no => no.1 (always n (by omega)))]

theorem budget (solid : ∀ x ∈ xs, Solid x)
    (data : ∀ j, j < n → (sample (resolv xs) u e j ↔ z j)) :
    hits (falling z) n ≤ xs.length := by
  induction xs generalizing z
  · rw [free (fun i lt => (data _ lt).mp (by simp [sample,resolv]))]
    exact Nat.le_refl _
  rename_i x xs ih
  have one := (solid x (.head _)).one u e n
  have rest := ih (fun y mem => solid y (.tail _ mem))
    (z := sample (resolv xs) u e) (fun _ _ => Iff.rfl)
  have split : ∀ i, i < n → (z i ↔ sample x u e i ∧ sample (resolv xs) u e i) := by
    intro i lt
    rw [← data i lt]
    simp [sample,resolv]
  have := join split
  rw [List.length_cons]
  omega

theorem lower (solid : ∀ x ∈ xs, Solid x)
    (data : Table (resolv xs) u e n z) : hits (falling z) (n+1) ≤ xs.length := by
  exact budget (u := u) (e := e) solid fun j lt => data j (by omega) _ (by omega) (by omega)

end Pinwheel.Collective.Address
