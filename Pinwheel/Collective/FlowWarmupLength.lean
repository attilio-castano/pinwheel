import Pinwheel.Collective.FlowWarmup

/-! Uniform public preparation of both interfaces needs three slots. -/
namespace Pinwheel.Collective.Flow.Share

open Duplex

variable {ι κ : Type} {s : Phase} {f c d : Pair}
    {g : List ι} {h : List κ} {w : List (Action ι)} {v : List (Action κ)}

def prior (g : List ι) (w : List (Action ι)) := play g (fun _ => .live) w
def seenA (g : List ι) (w : List (Action ι)) := (prior g w).words.map Pair.left

theorem fresh : update .live f c d ≠ .a5 := by
  grind [update]

theorem reaches4 (a : update s f c d = .a4) : f.left = true := by
  cases s <;> grind [update]

theorem reaches5 (x : s ≠ .a5) (a : update s f c d = .a5) : f.left = false := by
  cases s <;> grind [update]

theorem dates {p : States ι} : (play g p w).words.length = w.length := by
  induction w generalizing p <;> simp_all [play]

theorem at_least_three (i : ι) (j : κ)
    (a : (prior g w).finish i = .a4) (b : (prior h v).finish j = .a5)
    (e : seenA g w = seenA h v) : 3 ≤ w.length := by
  have t := congrArg List.length e
  simp [seenA,prior,dates] at t
  cases v
  · contradiction
  rename_i x v
  cases v
  · exact False.elim (fresh (c:=x.keep) b)
  rename_i y v
  cases v
  · cases w
    · contradiction
    rename_i u w
    cases w
    · simp at t
    rename_i l w
    have z : w = [] := by simpa using t
    subst w
    simp only [seenA,prior,play,List.map_cons,List.cons.injEq] at e
    have d := reaches5 (s:=next h x (fun _ => .live) j) (fresh (c:=x.keep)) b
    have r := reaches4 a
    rw [e.2.1,d] at r
    contradiction
  rw [t]
  simp

theorem uniform {X Y : Type} {fine : Bool} {u : X → Event ι} {v : Y → Event κ}
    {w : X → List (Action ι)} {z : Y → List (Action κ)} {t : List Bool}
    (x0 : First fine u = offOnly) (x1 : Second fine u = unit) (y0 : First fine v = held)
    (l : ∀ x, (u x).before = (prior g (w x)).finish ∧ seenA g (w x) = t)
    (r : ∀ y, (v y).before = (prior h (z y)).finish ∧ seenA h (z y) = t) :
    3 ≤ t.length := by
  obtain ⟨x,i,a⟩ := needs_four x0 x1
  obtain ⟨y,j,b⟩ := needs_five y0
  rw [(l x).1] at a
  rw [(r y).1] at b
  rw [←(l x).2,seenA,List.length_map,prior,dates]
  exact at_least_three _ _ a b ((l x).2.trans (r y).2.symm)

end Pinwheel.Collective.Flow.Share
