import Pinwheel.Collective.FlowListen

/-! A finite certificate for a nondestructive group test, including
absent groups and sites in different phases of the same hold. -/
namespace Pinwheel.Collective.Flow.Listen

open Duplex Screen

variable {ι : Type} {g : List ι} {s u y : Pool ι} {w a : List (Action ι)}
  {x d : Mask ι} {j t : Nat} {v : Bool}

def accepts (w : List (Action Bool)) (j : Nat) :=
  Four.panels.all fun a => Four.panels.all fun b =>
    let g := Role.board a b
    let z := run g (enroll Prod.snd) (w.map (Copy.action Prod.fst))
    (g.all fun i => z.finish i == enroll Prod.snd i) &&
      (z.words[j]?.map Pair.right == some (b true))

theorem answer : Role.appears g d x true true = seen g x d := by
  apply Bool.eq_iff_iff.mpr
  simp [Role.appears,seen_iff]
  grind

theorem observed {l : List (Action Bool)} (c : Covers g) (k : Valid l) (p : accepts l j = true) :
    Gives g (enroll x) (l.map (Copy.action d)) (enroll x) j (seen g x d) := by
  have z := List.all_eq_true.mp (List.all_eq_true.mp p _ (Four.all_panels (Role.appears g d x false))) _
    (Four.all_panels (Role.appears g d x true))
  have t := Copy.copy (Role.picture (q:=g) (f:=d) (x:=x))
    (ordered_macro (s:=enroll Prod.snd) (Role.valid (f:=Prod.fst) k))
  rw [Role.actions] at t
  obtain ⟨e,u⟩ := Bool.and_eq_true_iff.mp z
  refine ⟨_,t,?_,?_⟩
  · funext i
    exact beq_iff_eq.mp (List.all_eq_true.mp e _ ((Role.picture (q:=g) (f:=d) (x:=x) _).mpr ⟨i,c i,rfl⟩))
  rw [←answer]
  exact Option.map_eq_some_iff.mp (beq_iff_eq.mp u)

def solo : List (Trio.Cmd Bool) := [.P id,.B everybody,.B nobody]

def ballot := [Duo.ballot .cross .same,Duo.intoD,Duo.clear]

def short := [Duo.ballot .same .early,Duo.clear]

theorem test_solo : accepts (Trio.tape solo) 0 = true := by
  decide +kernel

theorem test_ballot (b : Bool) : accepts (Duo.tape b ballot) 1 = true := by
  cases b <;> decide +kernel

theorem test_short : accepts (Duo.tape false short) 0 = true := by
  decide +kernel

theorem listen_solo (c : Covers g) :
    Gives g (enroll x) (Trio.tape (solo.map (Trio.rename d))) (enroll x) 0 (seen g x d) := by
  rw [Trio.renamed]
  exact observed c Trio.valid test_solo

theorem listen_ballot (c : Covers g) (b : Bool) :
    Gives g (enroll x) (Duo.tape b (ballot.map (Duo.rename d))) (enroll x) 1 (seen g x d) := by
  rw [Duo.renamed]
  exact observed c Duo.valid (test_ballot b)

theorem listen_short (c : Covers g) :
    Gives g (enroll x) (Duo.tape false (short.map (Duo.rename d))) (enroll x) 0 (seen g x d) := by
  rw [Duo.renamed]
  exact observed c Duo.valid test_short

end Pinwheel.Collective.Flow.Listen
