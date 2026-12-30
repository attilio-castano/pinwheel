import Pinwheel.Collective.AllocationEmit

/-! A stream interface for composition. A line must be high at
the guaranteed sample of a true event. For a false event it must
block all three potential samples. Data between events is irrelevant. -/
namespace Pinwheel.Collective.Allocation

open Classical Program.StreamingReady Pipeline Skew Ordinal
open Strobe hiding hits
open Options (hits)
variable {bus f t m n j i u q c d r k : Nat}
variable {p : Program} {h : Execution bus p} {g : Shape} {z : Stream}
variable {v : Fin 3} {lag : Lag}
variable {x y a b : Line} {w : Stream} {bid : Bid}

def Carries (x : Line) (t m : Nat) (z : Stream) :=
  ∀ j, j < m → Aperture x (t+12*j) (z j)

def together (x y : Line) : Line := fun i => x i ∧ y i

structure Beat (x : Line) (t m : Nat) : Prop where
  pre : ∀ i, t ≤ i+7 → i < t → ¬x i
  pulse : ∀ j, j < m → x (t+12*j+1)
  gap : ∀ j, j+1 < m → quiet x (t+12*j+3) (t+12*j+12)

structure Clocked (g : Shape) (h : Execution bus p) (x : Line) (t m c : Nat) : Prop where
  launch : ∃ f, Launch g h f c ∧ f+12 = t
  last : Alignment.Final h t
  inputs : ∃ a, Beat a t m ∧ ∀ i, t ≤ i+7 → (contact h i ↔ a i ∧ x i)

theorem Carries.and (one : Carries x t m z) (two : Carries y t m w) :
    Carries (together x y) t m (fun j => z j ∧ w j) := by
  intro j lt
  refine ⟨fun ok => ⟨(one j lt).core ok.1,(two j lt).core ok.2⟩,?_⟩
  intro no i lo hi on
  apply no
  exact ⟨byContradiction (fun h => (one j lt).block h i lo hi on.1),
    byContradiction (fun h => (two j lt).block h i lo hi on.2)⟩

theorem Emits.next (wire : Emits h t m z) (v : Fin 3) (lag : Lag) :
    Carries (quietPin h v lag) (t+6) m z := by
  intro j lt
  rw [show t+6+12*j = t+12*j+6 by omega]
  exact wire _ _ _ lt

theorem Clocked.run (sense : g.sense = true) (go : Clocked g h x t m c)
    (line : Carries x t m z) : Running g h t m c z := by
  obtain ⟨f,start,rfl⟩ := go.launch
  obtain ⟨a,clock,eq⟩ := go.inputs
  refine ⟨⟨?_,?_,?_⟩,sense,?_,go.last⟩
  · exact fun j lt yes => (eq _ (by omega)).mpr ⟨clock.pulse j lt,(line j lt).core yes⟩
  · intro j lt no i lo hi
    exact Bool.eq_false_iff.mpr (fun hit => (line j lt).block no i lo hi ((eq i (by omega)).mp hit).2)
  · intro j lt i lo hi
    exact Bool.eq_false_iff.mpr (fun hit => clock.gap j lt i lo hi ((eq i (by omega)).mp hit).1)
  apply start.begin.1.silent (by omega)
  rw [sense]
  intro i lo hi
  exact Bool.eq_false_iff.mpr (fun hit => clock.pre i (by omega) hi ((eq i (by omega)).mp hit).1)

end Pinwheel.Collective.Allocation
