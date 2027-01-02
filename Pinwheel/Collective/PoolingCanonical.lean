import Pinwheel.Collective.PoolingForced

/-! Canonical codes need one coordinate per minimal table and
one for every possible one-grant addition. Allow pairing at three levels. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}
variable {p q : Fin n → Fin k} {j : Fin n × Fin m}

theorem spikes (n k m : Nat) : Whole (Spike n k m) (k^n*(n*m)) :=
  ((Pairs.fins k).arrows n).prod ((Pairs.fins n).prod (Pairs.fins m))

theorem tests (n k m : Nat) : Whole (Test n k m) (k^n*(n*m+1)) :=
  ((Pairs.fins k).arrows n).prod (optional ((Pairs.fins n).prod (Pairs.fins m)))

theorem rise.diff {l : I} (fit : Levels e 2) (first : rise e (p,none) l)
    (second : rise e (p,some j) l) : False := by
  have := fit (added p j) l
  simp only [rise,raised,prior] at first second
  omega

theorem Canon.binary (c : Canon e) (emb : Embeds e incl) (pos : 0 < n)
    (size : Few (fun _ : I => True) r) (fit : Levels e 2) : k^n*(n*m+1) ≤ r := by
  apply count (tests _ _ _) size _ (emb.riseAt pos)
  rintro ⟨p,u⟩ ⟨q,v⟩ l s t
  have eq := rise.path c emb s t
  subst q
  cases u <;> cases v
  · rfl
  · exact False.elim (rise.diff fit s t)
  · exact False.elim (rise.diff fit t s)
  rw [rise.grant c emb s t]

theorem Canon.chains (c : Canon e) (emb : Embeds e incl) (pos : 0 < n)
    (size : Few (fun _ : I => True) r) : k^n*(n*m) ≤ r := by
  apply count (spikes _ _ _) size (fun x => rise e (x.1,some x.2)) (fun _ => emb.riseAt pos _)
  rintro ⟨p,u⟩ ⟨q,v⟩ l s t
  have eq := rise.path c emb s t
  change p = q at eq
  subst q
  exact Prod.ext rfl (rise.grant c emb s t)

noncomputable def plain (x : Plan n k m) (h : Test n k m) :=
  bit (incl (raised h.1 h.2) x)

noncomputable def stacked (x : Plan n k m) (h : Spike n k m) :=
  level (incl (atom h.1 m) x) (incl (added h.1 h.2) x)

theorem plain.code : Canon (plain (n := n) (k := k) (m := m)) := by
  intro x y h
  unfold plain bit
  simp only [common.glb]
  split <;> split <;> grind

theorem plain.emb : Embeds (plain (n := n) (k := k) (m := m)) incl := by
  intro x y
  simp only [plain,bit.le]
  exact allTests

theorem added.smaller (p : Fin n → Fin k) (j : Fin n × Fin m) :
    incl (atom p m) (added p j) := by
  exact atom.test.mpr (added.test.mp (incl.refl _)).1

theorem pile {a b c d : Prop} (one : b → a) (two : d → c) :
    level (a ∧ c) (b ∧ d) = min (level a b) (level c d) := by
  unfold level bit
  grind

theorem stacked.code : Canon (stacked (n := n) (k := k) (m := m)) := by
  intro x y h
  simp only [stacked,common.glb]
  exact pile (fun on => (added.smaller _ _).trans on) (fun on => (added.smaller _ _).trans on)

theorem stacked.emb (j : Fin n × Fin m) : Embeds (stacked (n := n) (k := k) (m := m)) incl := by
  intro x y
  constructor
  · intro sub h; exact level.le (fun on => on.trans sub) (fun on => on.trans sub)
  intro up
  apply allTests.mpr
  rintro ⟨p,_|o⟩
  · exact level.pass (up (p,j)) (fun h => (added.smaller _ _).trans h)
  exact level.top (up (p,o))

end Pinwheel.Collective.Pooling
