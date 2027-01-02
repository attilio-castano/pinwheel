import Pinwheel.Collective.PoolingLevels

/-! Minimal tables demand a single resource in every window.
Add just one grant. Its disappearance leaves the original table. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}
variable {p q : Fin n → Fin k} {j : Fin n × Fin m}

abbrev Spike (n k m : Nat) := (Fin n → Fin k) × Fin n × Fin m
abbrev Test (n k m : Nat) := (Fin n → Fin k) × Option (Fin n × Fin m)

def empty (n k m : Nat) : Plan n k m := tidy (fun _ _ => False) (fun _ _ _ => False)

def added (p : Fin n → Fin k) (j : Fin n × Fin m) : Plan n k m :=
  tidy (fun i b => p i = b) (fun i _ a => j = (i,a))

def prior (p : Fin n → Fin k) : Option (Fin n × Fin m) → Plan n k m
  | none => empty _ _ _
  | some _ => atom p _

def raised (p : Fin n → Fin k) : Option (Fin n × Fin m) → Plan n k m
  | none => atom p _
  | some j => added p j

def holds (p : Fin n → Fin k) (x : Plan n k m) := ∀ i, x.ask i (p i)

theorem empty.le (x : Plan n k m) : incl (empty _ _ _) x := by
  exact ⟨fun _ _ h => False.elim h.2,fun _ _ _ h => False.elim h.2.1⟩

theorem atom.test : incl (atom p m) x ↔ holds p x := by
  constructor
  · exact fun sub i => sub.1 i _ ((atom.ask _).mpr rfl)
  intro asked
  refine ⟨?_,fun _ _ _ h => False.elim (atom.off p h)⟩
  intro i b on
  rw [← (atom.ask _).mp on]
  exact asked i

theorem added.test : incl (added p j) x ↔ holds p x ∧ x.grant j.1 (p j.1) j.2 := by
  constructor
  · intro sub
    exact ⟨fun i => sub.1 _ _ ⟨fun _ => ⟨_,rfl⟩,rfl⟩,
    sub.2 _ _ _ ⟨fun _ => ⟨_,rfl⟩,rfl,rfl⟩⟩
  rintro ⟨asked,on⟩
  constructor
  · intro i b h; rw [← h.2]; exact asked i
  intro i b a h
  obtain ⟨_,e,whereAt⟩ := h
  rw [←e]
  subst j
  exact on

theorem holds.row : x.ask i b ↔ ∃ p : Fin n → Fin k, p i = b ∧ holds p x := by
  constructor
  · intro yes
    obtain ⟨p,mem⟩ := Classical.axiomOfChoice (onTrack yes)
    exact ⟨p,(mem _).2 rfl,fun j => (mem j).1⟩
  rintro ⟨p,rfl,all⟩
  exact all i

theorem allTests : incl x y ↔ ∀ z : Test n k m,
    incl (raised z.1 z.2) x → incl (raised z.1 z.2) y := by
  refine ⟨fun sub _ on => on.trans sub,?_⟩
  intro pass
  constructor
  · intro i b on
    obtain ⟨p,rfl,yes⟩ := holds.row.mp on
    exact (atom.test.mp (pass (p,none) (atom.test.mpr yes))) i
  intro i b a on
  obtain ⟨p,rfl,yes⟩ := holds.row.mp (x.includes on)
  exact (added.test.mp (pass (p,some (i,a)) (added.test.mpr ⟨yes,on⟩))).2

end Pinwheel.Collective.Pooling
