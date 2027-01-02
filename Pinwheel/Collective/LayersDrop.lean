import Pinwheel.Collective.LayersSperner

/-! A receiving address can have any private deletion mask. Common resets erase earlier deletions. -/
namespace Pinwheel.Collective.Layers

variable {n k r i j : Nat} {b : Bool}
  {x y : Word} {A B : Family} {L : List Family}

inductive Offer where
  | reset
  | zero
  | one
  deriving DecidableEq, Repr

/-- Most recent first. True in a permission mask means keep on a yes. -/
def survives : List Offer → Word → Prop
  | [], [] => True
  | .reset::_, _::_ => True
  | .zero::ss, _::d => survives ss d
  | .one::ss, b::d => b ∧ survives ss d
  | _, _ => False

def marks : List Offer → Word
  | [] => []
  | .reset::ss => false :: ss.map (fun _ => false)
  | .zero::ss => false :: marks ss
  | .one::ss => true :: marks ss

variable {o : List Offer} {d : Word}

theorem marked (o : List Offer) : (marks o).length = o.length := by
  induction o
  · rfl
  · rename_i a o ih
    cases a <;> simp [marks,ih]

theorem allFalse (eq : o.length = d.length) :
    sub (o.map (fun _ => false)) d := by
  induction o generalizing d
  · cases d <;> simp_all [sub]
  · rename_i a o ih
    cases d
    · simp at eq
    · simp [sub,ih (by simpa using eq)]

theorem recover (eq : o.length = d.length) :
    survives o d ↔ sub (marks o) d := by
  induction o generalizing d
  · cases d <;> simp_all [survives,marks,sub]
  · rename_i a o ih
    cases d
    · simp at eq
    · rename_i b d
      have p : o.length = d.length := by simpa using eq
      cases a <;> simp [survives,marks,sub,ih p,allFalse p]

theorem trans {z : Word} (xy : sub x y) (yz : sub y z) : sub x z := by
  induction x generalizing y z
  · cases y <;> cases z <;> simp_all [sub]
  · rename_i a x ih
    cases y <;> cases z <;> simp_all [sub]
    exact ih xy.2 yz.2

variable {ι : Type} {g : List ι} {E : ι → Word} {D : ι → Word} {signal : ι → List Offer}

theorem capacity (nd : g.Nodup) (size : ∀ i ∈ g, (E i).length = n)
    (sep : ∀ i ∈ g, ∀ j ∈ g, sub (E i) (E j) → i = j) :
    g.length ≤ (layer n).length := by
  suffices (g.map E).length ≤ (layer n).length by simpa using this
  apply sperner
  · intro x hx
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hx
    exact size i mem
  · apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro i j h k neq eq
    exact neq (sep i h j k (by rw [eq]; exact refl _))
  · intro x hx y hy p
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp hy
    exact congrArg E (sep i h j k p)

theorem arbitrary (nd : g.Nodup) (length : ∀ i ∈ g, (signal i).length = n)
    (width : ∀ i ∈ g, (D i).length = n)
    (ok : ∀ i ∈ g, ∀ j ∈ g, survives (signal i) (D j) ↔ i = j) :
    g.length ≤ (layer n).length := by
  apply capacity nd (E:=fun i => marks (signal i)) (fun i h => (marked _).trans (length i h))
  intro i a j b p
  have t := (recover ((length j b).trans (width j b).symm)).mp ((ok j b j b).mpr rfl)
  exact (ok i a j b).mp ((recover ((length i a).trans (width j b).symm)).mpr (trans p t))

end Pinwheel.Collective.Layers
