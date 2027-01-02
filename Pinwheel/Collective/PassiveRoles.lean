import Pinwheel.Collective.PassiveProgram

/-! Check one empty role with a positive test, or two filled roles
with an inverted test on each input. Stop a plan at the first failure. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {P : Trial p q → Prop} {r : Tree p q A} {z : Panel p q}
variable {m n' : Nat} {B : Type}
open Options (hits)
open Pooling (bit)
variable {xs ys : List (Fin q)} {d : Fin q} {i' : Fin p}

def available (i : Fin p) (a : Fin q) (z : Panel p q) := ∃ b, z i a b

def group (i : Fin p) (xs : List (Fin q)) (z : Panel p q) :=
  ∀ a ∈ xs, available i a z

def absent (i : Fin p) (a : Fin q) : Pattern p q :=
  fun j => ⟨fun _ _ => False, fun d _ => j = i ∧ d = a⟩

theorem vacancy (i : Fin p) (a : Fin q) :
    land (absent i a) = fun z => ¬available i a z := by
  funext z
  apply propext
  constructor
  · rintro no ⟨b,yes⟩
    exact (no i a b).2 ⟨rfl,rfl⟩ yes
  intro off j d b
  refine ⟨False.elim,?_⟩
  rintro ⟨rfl,rfl⟩ on
  exact off ⟨b,on⟩

theorem absent.high (i : Fin p) (a : Fin q) : High (fun z => ¬available i a z) := by
  exact ⟨_,(vacancy i a).symm⟩

theorem absent.both (i j : Fin p) (a d : Fin q) :
    Allowed (fun z => available i a z ∧ available j d z) := by
  simpa [vacancy] using Allowed.two (absent i a) (absent j d)

theorem group.cons (i : Fin p) (a : Fin q) (xs : List (Fin q)) :
    group i (a::xs) = fun z => available i a z ∧ group i xs z := by
  funext z
  simp [group]

theorem group.done (i : Fin p) (P : Trial p q → Prop) (t k : Nat) :
    Solves P (group i []) t k := by
  have eq : group i (q := q) [] = fun _ => True := by funext z; simp [group]
  rw [eq]
  exact .fixed _ _ _ _

theorem group.single (ok : ∀ u, High u → P u) (tail : Solves P (group i xs) t (k+1))
    (a : Fin q) : Solves P (group i (a::xs)) (t+1) (k+1) := by
  have ask := decideWith (fun _ => False) (group i xs) (ok _ (absent.high i a))
    (.fixed _ _ _ _) tail
  rw [group.cons]
  have eq : (fun z => @ite Prop (¬available i a z) (propDecidable _) False (group i xs z)) =
      (fun z => available i a z ∧ group i xs z) := by
    funext z
    by_cases h : available i a z <;> simp [h]
  rw [←eq]
  exact ask

theorem Solves.gate (ok : P u) {v : Trial p q} (tail : Solves P v t k) :
    Solves P (fun z => u z ∧ v z) (t+1) (k+1) := by
  have ask := decideWith v (fun _ => False) ok tail (.fixed _ _ _ _)
  have eq : (fun z => @ite Prop (u z) (propDecidable _) (v z) False) =
      (fun z => u z ∧ v z) := by funext z; by_cases h : u z <;> simp [h]
  rw [←eq]
  exact ask

theorem group.double (tail : Solves Allowed (group i xs) t k) (a d : Fin q) :
    Solves Allowed (group i (a::d::xs)) (t+1) (k+1) := by
  rw [group.cons,group.cons]
  simpa only [and_assoc] using Solves.gate (absent.both i i a d) tail

theorem group.pairs (i : Fin p) (len : xs.length = 2*k) :
    Solves Allowed (group i xs) k k := by
  induction k generalizing xs
  · have nil : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact group.done _ _ _ _
  rename_i k ih
  cases xs
  · simp at len
  rename_i a l
  cases l
  · simp at len; omega
  rename_i b l
  exact group.double (ih (by simp at len; omega)) a b

theorem group.scan (i : Fin p) (xs : List (Fin q)) :
    Solves High (group i xs) xs.length 1 := by
  induction xs
  · exact group.done _ _ _ _
  rename_i a xs ih
  exact group.single (k := 0) (fun _ h => h) ih a

theorem group.combine (i : Fin p) (len : xs.length = n+2*k) (pos : 0 < k) :
    Solves Allowed (group i xs) (n+k) k := by
  induction n generalizing xs
  · rw [Nat.zero_add] at len ⊢
    exact group.pairs i len
  rename_i n ih
  cases xs
  · simp at len; omega
  rename_i a l
  rw [Nat.succ_add]
  cases k
  · omega
  apply group.single _ (ih (by simp at len; omega))
  rintro _ ⟨c,rfl⟩
  exact Allowed.all c

end Pinwheel.Collective.Passive
