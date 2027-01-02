import Pinwheel.Collective.PairsColumns
import Pinwheel.Collective.PairsSizes

/-! Charge every tap at the round assigned to its pair, so the
charge includes a singleton even if columns change names. -/
namespace Pinwheel.Collective.Pairs

open Concept Crossing Classical

variable {G : Type} {d h j : Nat}
variable {m n : Nat} {r : Context (Node d) G} {a : Fin m → Fin d}

def Active (r : Context (Node d) G) (b : G) := ∃ x, r x b

def Used (r : Context (Node d) G) (a : Fin m → Fin d) (t : Node d × G) :=
  r t.1 t.2 ∧ ∃ i e, t.1 = some (a i,e)

def price (m : Nat) := m*2^m

def debit (m : Nat) := m*2+price m

theorem Safe.width (ok : Safe r) (batch : Batch r a) : Many (Active r) (d*2+2^m) := by
  obtain ⟨f,owns⟩ := axiomOfChoice ok.singleton
  obtain ⟨g,picks⟩ := axiomOfChoice (ok.pick batch)
  have l : Many (fun b => ∃ x, Owns r x b) (d*2) := by
    apply distinct ((fins d).prod flags) f (fun x => ⟨x,owns x⟩)
    intro x y eq
    exact (owns x).unique (eq.symm ▸ owns y)
  have u : Many (fun b => r none b) (2^m) := by
    apply distinct (flags.arrows m) g (fun x => (picks x).1)
    intro x y eq
    exact (picks x).unique (eq.symm ▸ picks y)
  apply implies (together l u ?_)
  · rintro b (⟨x,single⟩|lit)
    · exact ⟨_,(single _).mpr rfl⟩
    exact ⟨_,lit⟩
  rintro b ⟨x,only⟩ yes
  cases (only _).mp yes

theorem Safe.flag (ok : Safe r) (batch : Batch r a) :
    Many (fun t : Node d × G => t.1 = none ∧ r none t.2) (2^m) := by
  obtain ⟨g,picks⟩ := axiomOfChoice (ok.pick batch)
  apply distinct (flags.arrows m) (fun w => (none,g w)) (fun w => ⟨rfl,(picks w).1⟩)
  intro x y eq
  have same : g x = g y := congrArg Prod.snd eq
  exact (picks x).unique (same.symm ▸ picks y)

theorem Safe.protect (ok : Safe r) (batch : Batch r a) :
    Many (fun t => Used r a t ∧ ¬r none t.2) (m*2) := by
  obtain ⟨f,owns⟩ := axiomOfChoice ok.singleton
  apply distinct ((fins m).prod flags) (fun t => (some (a t.1,t.2), f (a t.1,t.2)))
  · rintro ⟨i,e⟩
    refine ⟨⟨(owns (a i,e) _).mpr rfl,i,e,rfl⟩,?_⟩
    intro yes
    cases (owns (a i,e) _).mp yes
  rintro ⟨i,e⟩ ⟨j,b⟩ eq
  have same : some (a i,e) = some (a j,b) := congrArg Prod.fst eq
  obtain ⟨s,t⟩ := Prod.mk.inj (Option.some.inj same)
  rw [batch.1 s,t]

theorem Safe.extra (ok : Safe r) (batch : Batch r a) :
    Many (fun t => Used r a t ∧ r none t.2) (price m) := by
  obtain ⟨g,picks⟩ := axiomOfChoice (ok.pick batch)
  apply distinct ((fins m).prod (flags.arrows m)) (fun t => (some (a t.1,t.2 t.1),g t.2))
  · rintro ⟨i,w⟩
    exact ⟨⟨((picks w).2 i _).mpr rfl,i,_,rfl⟩,(picks w).1⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have same : g x = g y := congrArg Prod.snd eq
  have up : some (a i,x i) = some (a j,y j) := congrArg Prod.fst eq
  have ij := batch.1 (congrArg Prod.fst (Option.some.inj up))
  rw [ij,(picks x).unique (same.symm ▸ picks y)]

theorem Safe.taps (ok : Safe r) (batch : Batch r a) : Many (Used r a) (debit m) := by
  apply implies (together (ok.protect batch) (ok.extra batch) (fun _ x y => x.2 y.2))
  exact fun _ hit => hit.elim And.left And.left

end Pinwheel.Collective.Pairs
