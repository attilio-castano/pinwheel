import Pinwheel.Collective.RemotenessRecover

/-! A move changes the player to move. A player with no allowed move loses.
Bounds are on the number of moves that can be forced in the worst case. -/
namespace Pinwheel.Collective.Remoteness



structure Arena (V : Type) where
  allowed : V → Bool
  moves : V → List V

def Move (g : Arena V) (v w : V) := w ∈ g.moves v ∧ g.allowed w

def step (g : Arena V) (x : Bits V) : Bits V :=
  fun v => g.allowed v && !(g.moves v).any x

/-- Win in at most 2k−1 plies for k positive. A witness must
choose a move and cover every allowed reply by a smaller witness. -/
def Win (g : Arena V) : Nat → V → Prop
  | 0, _ => False
  | k+1, v => g.allowed v ∧ ∃ w, Move g v w ∧ ∀ u, Move g w u → Win g k u

/-- Forced loss in at most 2k plies, including zero at a terminal. -/
def Loss (g : Arena V) (k : Nat) (v : V) :=
  g.allowed v ∧ ∀ w, Move g v w → Win g k w

def Draw (g : Arena V) (v : V) :=
  g.allowed v ∧ (∀ k, ¬ Win g k v) ∧ (∀ k, ¬ Loss g k v)

variable {V : Type} {t i j k n m : Nat} {v w : V} {g : Arena V}

theorem step.yes (g : Arena V) (x : Bits V) (v : V) :
    step g x v ↔ g.allowed v ∧ ∀ w ∈ g.moves v, ¬x w := by
  simp [step]

theorem step.reverses (g : Arena V) : Reverses (step g) := by
  intro x y le v yes
  obtain ⟨live,safe⟩ := (step.yes _ _ _).mp yes
  exact (step.yes _ _ _).mpr ⟨live, fun w mem yes => safe w mem (le w yes)⟩

theorem step.live (hit : run (step g) t v) : g.allowed v := by
  cases t
  · contradiction
  exact ((step.yes _ _ _).mp hit).1

theorem step.succ (g : Arena V) (v t) :
    run (step g) (t+1) v ↔ g.allowed v ∧ ∀ w, Move g v w → ¬run (step g) t w := by
  rw [run, step.yes]
  exact and_congr_right fun _ => ⟨fun safe w m => safe w m.1,
    fun safe w m hit => safe w ⟨m,step.live hit⟩ hit⟩

theorem step.first (g : Arena V) (v) : run (step g) 1 v = g.allowed v := by
  rw [Bool.eq_iff_iff, step.succ]; simp [run]

theorem Loss.even (g : Arena V) (k : Nat)
    (prior : ∀ w, run (step g) (2*k+1) w ↔ g.allowed w ∧ ¬Win g k w) (v) :
    run (step g) (2*k+2) v ↔ Loss g k v := by
  rw [step.succ, Loss]
  refine and_congr_right (fun _ => forall_congr' (fun w => imp_congr_right (fun e => ?_)))
  simp [prior w, e.2]

theorem Win.next (g : Arena V) (v k) :
    Win g (k+1) v ↔ g.allowed v ∧ ∃ w, Move g v w ∧ Loss g k w := by
  rw [Win]
  exact and_congr_right fun _ => ⟨fun ⟨w,e,safe⟩ => ⟨w,e,e.2,safe⟩, fun ⟨w,e,_,safe⟩ => ⟨w,e,safe⟩⟩

theorem Win.odd (g : Arena V) (k : Nat) (v) :
    run (step g) (2*k+1) v ↔ g.allowed v ∧ ¬Win g k v := by
  induction k generalizing v
  · rw [step.first]; simp [Win]
  rename_i k ih
  rw [show 2*(k+1)+1 = 2*k+2+1 by omega, step.succ, Win.next]
  refine and_congr_right fun allowed => ?_
  simp [allowed,Loss.even g k ih]

theorem losses (g : Arena V) (k : Nat) (v) : run (step g) (2*k+2) v ↔ Loss g k v := by
  exact Loss.even g k (Win.odd g k) v

theorem wins (g : Arena V) (k : Nat) (v) :
    Win g k v ↔ g.allowed v ∧ ¬run (step g) (2*k+1) v := by
  rw [Win.odd]
  constructor
  · intro ok; have live : g.allowed v := by cases k; contradiction; exact (Win.next _ _ _ |>.mp ok).1
    exact ⟨live,fun e => e.2 ok⟩
  rintro ⟨live,no⟩; exact Classical.byContradiction fun bad => no ⟨live,bad⟩

theorem Draw.stays (pos : Draw g v) (t) : run (step g) t v = odd t := by
  by_cases zero : t = 0
  · subst t; rfl
  by_cases even : t%2 = 0
  · have no := pos.2.2 ((t-2)/2)
    rw [← losses, show 2*((t-2)/2)+2 = t by omega] at no
    simpa [odd, even] using no
  have yes := (Win.odd g (t/2) v).mpr ⟨pos.1,pos.2.1 _⟩
  rw [show 2*(t/2)+1 = t by omega] at yes
  rw [yes, odd, decide_eq_true (by omega)]

theorem Changes.allowed (c : Changes (step g) v t) : g.allowed v := by
  rw [← step.first]; exact c.alternates (step.reverses _) (by omega)

theorem Changes.forcesLoss (c : Changes (step g) v t) (k) :
    Loss g k v ↔ t%2 = 0 ∧ t ≤ 2*k := by
  rw [← losses]
  by_cases small : 2*k+2 ≤ t+1
  · rw [c.alternates (step.reverses _) small, decide_eq_true_eq]; omega
  rw [c.final (step.reverses _) (by omega), decide_eq_true_eq]; omega

theorem Changes.forcesWin (c : Changes (step g) v t) (k) :
    Win g k v ↔ t%2 = 1 ∧ t < 2*k := by
  rw [wins, and_iff_right c.allowed]
  by_cases small : 2*k+1 ≤ t+1
  · rw [c.alternates (step.reverses _) small, decide_eq_true_eq]; omega
  rw [c.final (step.reverses _) (by omega), decide_eq_true_eq]; omega

theorem Mode.draw (h : Mode (step g) v .alternating) : Draw g v := by
  have wave := h.trace (step.reverses _)
  refine ⟨?_,?_,?_⟩
  · rw [← step.first, wave]; rfl
  · intro k; rw [wins, wave, Label.bit, odd, decide_eq_true (by omega)]; simp
  intro k; rw [← losses, wave, Label.bit, odd, decide_eq_false (by omega)]; decide

end Pinwheel.Collective.Remoteness
