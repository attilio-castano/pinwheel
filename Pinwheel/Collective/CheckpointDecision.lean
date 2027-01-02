import Pinwheel.Collective.CheckpointNormal

/-! Realize the normal form with one test per label and any value on one final contact. -/
namespace Pinwheel.Collective.Checkpoint

variable {α : Type} {v : Test} {vs : List Test} {bs cs : List Bool}
  {f : α → Result} {fs : List (α → Result)} {xs : List α} {n : Nat}
variable {g : List α} {p : Rule α} {ps : List (Rule α)} {z : α → Bool}

open Listen (basis bits)

def applyRule [DecidableEq α] (g : List α) (z : α → Bool) (p : Rule α) (x : α) :=
  row (select (g.map p.accept) p.bit) (bits (basis g) x ++ [z x])

def allPass : List (Rule α) → List α → Bool
  | p::ps,x::xs => p.accept x && allPass ps xs
  | _,_ => true

variable [DecidableEq α]

theorem choice {x : α} (u : x ∈ g) :
    (applyRule g z p x).pass = p.accept x ∧
    (applyRule g z p x).paid = (p.bit && !p.accept x).toNat := by
  have a : (bits (basis g) x).length = (g.map p.accept).length := by simp [basis,bits]
  have r := selectLaw (b:=p.bit) (ds:=[z x]) a
  simp only [accepted,decide_eq_true u,Bool.true_and] at r
  exact r

theorem decision (u : xs ⊆ g) :
    let x := readAll (ps.map (applyRule g z)) xs
    x.pass = allPass ps xs ∧ x.paid = (decideAt ps xs).toNat := by
  induction ps generalizing xs
  · exact ⟨rfl,rfl⟩
  rename_i p ps ih
  cases xs
  · exact ⟨rfl,rfl⟩
  rename_i x xs
  obtain ⟨a,b⟩ := ih (xs:=xs) (fun y h => u (List.mem_cons_of_mem _ h))
  obtain ⟨m,n⟩ := choice (p:=p) (z:=z) (u List.mem_cons_self)
  dsimp only
  rw [List.map_cons,readAll,allPass,decideAt,carry,m,a]
  refine ⟨rfl,?_⟩
  rw [link,m]
  cases d : p.accept x <;> simp [n,d,b]

end Pinwheel.Collective.Checkpoint
