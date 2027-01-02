import Pinwheel.Collective.RemotenessPlay

/-! A draw admits a move back into the draw region. A finite position
admits a legal move reducing its remoteness by exactly one unless terminal. -/
namespace Pinwheel.Collective.Remoteness

variable {V : Type} {t i j k n m : Nat} {v w : V} {g : Arena V}

def Solves (g : Arena V) (v : V) : Label → Prop
  | .off => g.allowed v = false
  | .alternating => Draw g v
  | .fixed d => g.allowed v ∧
    (∀ k, Win g k v ↔ d%2 = 1 ∧ d < 2*k) ∧
    (∀ k, Loss g k v ↔ d%2 = 0 ∧ d ≤ 2*k)

theorem Mode.solve {a} (label : Mode (step g) v a) : Solves g v a := by
  cases label
  · rename_i no; rwa [Solves, ← step.first]
  · rename_i yes keep; exact Mode.draw (.alternating yes keep)
  rename_i t c; exact ⟨c.allowed,c.forcesWin,c.forcesLoss⟩

theorem score {a : Arena (Fin m)} (enough : m < n) (x) :
    Solves a x (decode n (Hits (step a) x n)) := by
  exact (decoding (step.reverses a) enough x).solve

theorem Draw.noLoss (d : Draw g v) (move : Move g v w) (k) : ¬Loss g k w := by
  intro lost
  exact d.2.1 (k+1) ((Win.next _ _ _).mpr ⟨d.1,w,move,lost⟩)

theorem Changes.move (c : Changes (step g) v (t+1)) :
    ∃ w, Move g v w ∧ Changes (step g) w t := by
  apply Classical.byContradiction; intro none
  apply c
  rw [Bool.eq_iff_iff, step.succ, step.succ]
  refine and_congr_right fun _ => forall_congr' (fun w => imp_congr_right (fun move => ?_))
  have same : run (step g) t w = run (step g) (t+2) w := by
    apply Classical.byContradiction; intro ne; exact none ⟨w,move,ne⟩
  rw [same]

theorem Draw.escape {arena : Arena (Fin m)} {x} (d : Draw arena x) :
    ∃ y, Move arena x y ∧ Draw arena y := by
  apply Classical.byContradiction; intro none
  apply d.2.2 m
  refine ⟨d.1, ?_⟩
  intro y move
  obtain ⟨a,status⟩ := mode (step arena) y
  cases status
  · rename_i no; rw [step.first,move.2] at no; contradiction
  · rename_i yes keep; exact False.elim (none ⟨y,move, Mode.draw (.alternating yes keep)⟩)
  rename_i t c
  have small := c.bound (step.reverses arena)
  have ok := d.noLoss move m
  rw [c.forcesLoss] at ok
  rw [c.forcesWin]; omega

theorem Changes.terminal (c : Changes (step g) v 0) : ∀ w, ¬Move g v w := by
  intro w move; have lost := (c.forcesLoss 0).mpr ⟨rfl, Nat.le_refl _⟩
  exact lost.2 w move

theorem firstMove {arena : Arena (Fin m)} {x} (enough : m < n)
    (hit : decode n (Hits (step arena) x n) = .fixed (t+1)) :
    ∃ y, Move arena x y ∧ decode n (Hits (step arena) y n) = .fixed t := by
  have here := decoding (step.reverses arena) enough x
  rw [hit] at here; cases here
  rename_i c; obtain ⟨y,legal,prior⟩ := c.move
  have anti := step.reverses arena
  exact ⟨y,legal,(Mode.fixed prior).read anti ((Mode.fixed prior).limit anti enough)⟩

end Pinwheel.Collective.Remoteness
