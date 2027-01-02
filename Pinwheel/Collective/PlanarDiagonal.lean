import Pinwheel.Collective.PlanarMinimum

/-! Independently routed diagonals suffice for the greedy construction. -/
namespace Pinwheel.Collective.Planar

open Synthesis

variable {D : Grid} {p q r : Track} {G : Paths} {i j a b u v x y : Int} {t z : Nat}

/-- The choices at nonconsecutive parts of a diagonal can be independent. -/
structure Diagonal (D : Grid) (d : Int) (R : Int → Track) : Prop where
  path : ∀ {i j}, Cell D i j → j-i = d → Path D i j (R i)
  step : ∀ {i j}, Cell D i j → Cell D (i-1) (j-1) → j-i = d → Below D (R (i-1)) (R i)

def Runs (D : Grid) :=
  ∀ d, 0 ≤ d → ∃ R, Diagonal D d R

structure Prefix (D : Grid) (G : Paths) (n : Int) : Prop where
  ready : ∀ {i j}, Cell D i j → i+j < n → Candidate D G i j (G i j)
  least : ∀ {i j}, Cell D i j → i+j < n → ∀ {p}, Candidate D G i j p →
    ∀ t, t ≤ D.n → G i j t ≤ p t

def blend (G : Paths) (R : Int → Track) (i j : Int) (t : Nat) :=
  if i < j then max (R i t) (G i (j-1) t) else R i t

variable {n d : Int} {R : Int → Track}
variable (g : Prefix D G n)
include g

theorem Prefix.monotone (l : Cell D i j) (r : Cell D a b) (start : i ≤ a)
    (finish : j ≤ b) (rank : a+b < n) (t) (time : t ≤ D.n) : G i j t ≤ G a b t := by
  have p := g.ready l (by omega); have q := g.ready r rank
  have valid := p.toPath.min q.toPath start finish
  suffices Clears D G i j (fun t => min (G i j t) (G a b t)) by
    have := g.least l (by omega) ⟨valid,this⟩ t time; omega
  intro u v c small low z stop
  have := p.clear u v c small low z stop
  have := q.clear u v c (by omega) (by omega) z stop; dsimp only; omega

theorem Prefix.path (diag : Diagonal D d R) (l : Cell D i j) (disp : j-i = d)
    (rank : i+j ≤ n) : Path D i j (blend G R i j) := by
  unfold blend
  have p := diag.path l disp
  by_cases pos : i < j
  · have q := g.ready (l.row (b := j-1) (by omega) (by omega)) (by omega)
    simpa only [if_pos pos] using p.max q.toPath (Int.le_refl _) (by omega)
  simpa only [if_neg pos] using p

theorem Prefix.step (diag : Diagonal D d R) (l : Cell D i j) (disp : j-i = d)
    (rank : i+j ≤ n) (prev : Cell D (i-1) (j-1)) :
    Below D (blend G R (i-1) (j-1)) (blend G R i j) := by
  intro t time
  have := diag.step l prev disp t time
  unfold blend
  by_cases pos : i < j
  · have c := l.row (b := j-1) (by omega) (by omega)
    have p := prev.row (b := j-1-1) (by omega) (by omega)
    have := (g.ready c (by omega)).clear _ _ p (by omega) (by omega) t time
    split <;> omega
  split <;> omega

theorem Prefix.route (diag : Diagonal D d R) (l : Cell D i j) (disp : j-i = d)
    (rank : i+j ≤ n) : Candidate D G i j (blend G R i j) := by
  generalize length : i.toNat = z
  induction z using Nat.strongRecOn generalizing i j
  rename_i z ih
  refine ⟨g.path diag l disp rank,?_⟩
  intro a b c start low t time
  have lo := c.lo; have hi := l.hi; have base := l.le
  have possible := Int.le_trans c.reach (D.cap.fifo _ (i-1) lo (by omega) (by omega))
  by_cases ok : j-1 ≤ D.H (i-1)
  · have prev : Cell D (i-1) (j-1) := ⟨by omega,by omega,by omega,ok⟩
    have candidate := ih (i-1).toNat (by omega) prev (by omega) (by omega) rfl
    have := g.least prev (by omega) candidate t time
    have := g.monotone c prev (by omega) (by omega) (by omega) t time
    have := g.step diag l disp rank prev t time
    omega
  have := D.cap.delay (i-1) (by omega) (by omega)
  have cell := l.row (b := j-1) (by omega) (by omega)
  have := (g.ready cell (by omega)).clear _ _ c start (by omega) t time
  unfold blend; split <;> omega

end Pinwheel.Collective.Planar
