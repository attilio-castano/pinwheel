import Pinwheel.Collective.PoolingSeparate
import Pinwheel.Collective.PairsSizes

/-! Count coordinates using finite covers. Pins may be unused,
so the cost is an upper bound on the size of the index type. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

def Canon (e : Plan n k m → I → Nat) :=
  ∀ x y i, e (common x y) i = min (e x i) (e y i)

def Cost (n k m t r : Nat) (canonical : Bool) :=
  ∃ (I : Type) (e : Plan n k m → I → Nat), Few (fun _ : I => True) r ∧
    Levels e t ∧ Enough e incl accepts ∧ (canonical → Canon e)

abbrev Point (n k m : Nat) := Fin n × Fin k × Fin m
abbrev Key (n k m : Nat) := Fin n × Fin k × Option (Fin m)

def has (x : Plan n k m) : Key n k m → Prop
  | (j,c,none) => x.ask j c
  | (j,c,some o) => x.grant j c o

theorem optional {A : Type} (u : Whole A r) : Whole (Option A) (r+1) := by
  obtain ⟨l,uniq,rfl,all⟩ := u
  refine ⟨none :: l.map some,List.nodup_cons.mpr ⟨by simp,image uniq (fun _ _ _ _ => Option.some.inj)⟩,
    by simp,?_⟩
  rintro (_|a) <;> simp [all]

theorem points (n k m : Nat) : Whole (Point n k m) (n*k*m) := by
  rw [Nat.mul_assoc]
  exact (Pairs.fins n).prod ((Pairs.fins k).prod (Pairs.fins m))

theorem keys (n k m : Nat) : Whole (Key n k m) (n*k*(m+1)) := by
  rw [Nat.mul_assoc]
  exact (Pairs.fins n).prod ((Pairs.fins k).prod (optional (Pairs.fins m)))

theorem fit {w : Nat} (index : Whole I w) (room : w ≤ r) : Few (fun _ : I => True) r := by
  obtain ⟨l,_,rfl,all⟩ := index
  exact ⟨l,room,fun x _ => all x⟩

theorem count {A : Type} {w : Nat} (u : Whole A w) (size : Few (fun _ : I => True) r)
    (pass : A → I → Prop) (find : ∀ x, ∃ l, pass x l)
    (single : ∀ x y l, pass x l → pass y l → x = y) : w ≤ r := by
  obtain ⟨f,pick⟩ := axiomOfChoice find
  apply Pairs.capacity _ size
  refine Pairs.distinct u f (fun _ => trivial) ?_
  intro x y eq
  exact single x y _ (pick x) (eq.symm ▸ pick y)

theorem Canon.emb (c : Canon e) (ok : Enough e incl accepts) : Embeds e incl := by
  intro x y
  have iff : incl x y ↔ common x y = x := by
    constructor
    · intro sub; exact (reduced.left x y).anti (common.glb.mpr ⟨incl.refl _,sub⟩)
    intro eq; exact eq ▸ reduced.right x y
  rw [iff]
  constructor
  · intro eq i
    have cap := c x y i
    rw [eq] at cap
    exact Nat.le_trans (Nat.le_of_eq cap) (Nat.min_le_right _ _)
  intro le
  suffices inj : ∀ u v, e u = e v → u = v by
    apply inj; funext i; rw [c,Nat.min_eq_left (le i)]
  intro u v equal
  have one (a : Plan n k m) : Inf incl (fun y => y = a) a :=
    ⟨fun _ yes => yes.symm ▸ incl.refl a,fun _ bound => bound _ rfl⟩
  apply reduced.faithful ok _ (one u) (one v)
  funext i t
  simp [Read,equal]

end Pinwheel.Collective.Pooling
