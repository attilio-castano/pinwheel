import Pinwheel.Collective.PairsModel

/-! Distinct witnesses for negative answers. These columns coexist
with separate singleton protectors for every data endpoint. -/
namespace Pinwheel.Collective.Pairs

open Concept Crossing Classical

variable {G : Type} {d h j : Nat}
variable {m n : Nat} {r : Context (Node d) G} {a : Fin m → Fin d}

def Owns (r : Context (Node d) G) (x : Mark d) (b : G) :=
  ∀ y, r y b ↔ y = some x

abbrev Word (n : Nat) := Fin n → Bool

def Picks (r : Context (Node d) G) (a : Fin m → Fin d) (w : Word m) (b : G) :=
  r none b ∧ ∀ i e, r (some (a i,e)) b ↔ e = w i

def opposite (a : Fin m → Fin d) (w : Word m) : Subset (Node d) :=
  fun x => ∃ i b, x = some (a i,b) ∧ b ≠ w i

def Batch (r : Context (Node d) G) (a : Fin m → Fin d) :=
  (∀ ⦃i j⦄, a i = a j → i = j) ∧ ∀ i, Fires r (a i)

theorem Safe.singleton (ok : Safe r) (x : Mark d) : ∃ b, Owns r x b := by
  let s : Subset (Node d) := fun y => y ≠ some x
  obtain ⟨b,yes,sub⟩ := counterexample (r := r) (s := s) (x := some x)
    (fun gain => ok s (some x) gain rfl)
  refine ⟨b,fun y => ⟨fun on => ?_,fun eq => eq.symm ▸ yes⟩⟩
  exact byContradiction fun bad => sub y bad on

theorem Batch.negative (batch : Batch r a) (w : Word m) : ¬alert (opposite a w) none := by
  rintro (⟨_,_,e,_⟩|⟨i,both⟩)
  · cases e
  obtain ⟨u,b,one,off⟩ := both true
  obtain ⟨v,c,two,no⟩ := both false
  simp only [Option.some.injEq,Prod.mk.injEq] at one two
  have eq := batch.1 (one.1.symm.trans two.1)
  grind

theorem Safe.pick (ok : Safe r) (batch : Batch r a) (w : Word m) :
    ∃ b, Picks r a w b := by
  obtain ⟨b,grant,sub⟩ := counterexample (r := r) (s := opposite a w) (x := none)
    (fun yes => batch.negative w (ok _ _ yes))
  refine ⟨b,grant,?_⟩
  have need (i : Fin m) (e : Bool) (edge : r (some (a i,e)) b) : e = w i :=
    byContradiction fun off => sub _ ⟨i,e,rfl,off⟩ edge
  intro i e
  refine ⟨need i e,?_⟩
  rintro rfl
  obtain ⟨y,⟨bit,rfl⟩,edge⟩ := batch.2 i b grant
  rwa [← need i bit edge]

theorem Picks.unique {b : G} {v w : Word m} (p : Picks r a v b) (q : Picks r a w b) : v = w := by
  funext i
  exact (q.2 i _).mp ((p.2 i _).mpr rfl)

theorem Owns.unique {x y : Mark d} {b : G} (p : Owns r x b) (q : Owns r y b) : x = y := by
  exact Option.some.inj ((q _).mp ((p _).mpr rfl))

end Pinwheel.Collective.Pairs
