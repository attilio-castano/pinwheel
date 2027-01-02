import Pinwheel.Collective.PoolingReach

/-! The three-requirement hypothesis matters. For a pair
of binary rows, four path tests can replace four demand bits. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

abbrev PairWire (m : Nat) := (Fin 2 → Fin 2) ⊕ Point 2 2 m

noncomputable def coupled (x : Plan 2 2 m) : PairWire m → Nat
  | .inl p => bit (holds p x)
  | .inr (i,b,a) => bit (x.grant i b a)

def pairTrace (e : Plan 2 2 m → I → Nat) (p : Fin 2 → Fin 2) :=
  Read e (fun z => z = atom (fun _ => 0) m ∨ z = atom p m)

theorem coupled.emb : Embeds (coupled (m := m)) incl := by
  intro x y
  constructor
  · rintro sub (p|⟨i,b,a⟩)
    · exact bit.le.mpr fun on j => sub.1 _ _ (on j)
    exact bit.le.mpr (sub.2 i b a)
  intro bd
  refine ⟨?_,fun i b a => bit.le.mp (bd (.inr (i,b,a)))⟩
  intro i b on
  obtain ⟨p,rfl,all⟩ := holds.row.mp on
  have yes : holds p y := bit.le.mp (bd (.inl p)) all
  exact yes i

theorem coupled.tight : Tight (coupled (m := m)) := by
  refine ⟨?_,?_,emb⟩
  · have l := Pairs.cover (p := fun v : PairWire m => ∃ p, v = .inl p)
      ((Pairs.fins 2).arrows 2) Sum.inl (by rintro _ ⟨p,rfl⟩; exact ⟨p,rfl⟩)
    have r := Pairs.cover (p := fun v : PairWire m => ∃ s, v = .inr s)
      (points 2 2 m) Sum.inr (by rintro _ ⟨p,rfl⟩; exact ⟨p,rfl⟩)
    rw [show 2*2*(m+1) = 2^2+2*2*m by omega]
    apply (l.add r).imp
    rintro (p|s) _ <;> simp
  rintro x (p|⟨i,b,a⟩) <;> simp only [coupled,bit] <;> split <;> decide

theorem coupled.zero {p : Fin 2 → Fin 2} (one : p 1 = 1) :
    pairTrace (coupled (m := m)) p = fun _ t => t ≤ 0 := by
  funext l t
  apply propext
  refine ⟨fun h => ?_,fun le _ _ => Nat.le_trans le (Nat.zero_le _)⟩
  have u := h _ (Or.inl rfl)
  have v := h _ (Or.inr rfl)
  rcases l with q|⟨i,b,a⟩
  · simp only [coupled,bit,holds,atom.ask] at u v
    split at u <;> split at v <;> grind
  simpa [coupled,bit,atom.off] using u

theorem coupled.exception (m : Nat) :
    Tight (coupled (m := m)) ∧ Enough (coupled (m := m)) incl accepts ∧
    ¬∃ g, Recover (coupled (m := m)) g := by
  refine ⟨tight,reduced.sufficient emb,?_⟩
  rintro ⟨g,h⟩
  let x : Plan 2 2 m := atom (fun _ => 0) m
  let y : Plan 2 2 m := atom id m
  let z : Plan 2 2 m := atom (fun _ => 1) m
  have live (p : Fin 2 → Fin 2) : Active (atom p m).ask := fun i => ⟨_,(atom.ask p).mpr rfl⟩
  have same : pairTrace (coupled (m := m)) id = pairTrace coupled (fun _ => 1) :=
    (zero rfl).trans (zero rfl).symm
  have left : view g (pairTrace coupled id) = merge x y := h.pair (live _) (live _)
  have right : view g (pairTrace coupled (fun _ => 1)) = merge x z := h.pair (live _) (live _)
  rw [same,right] at left
  have := congrArg (fun s : Sheet 2 2 m => s 0 0) left
  simp [x,y,z,merge,pack,atom.ask] at this

end Pinwheel.Collective.Pooling
