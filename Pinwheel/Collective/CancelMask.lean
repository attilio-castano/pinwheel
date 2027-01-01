import Pinwheel.Collective.CancelPlan

/-! Lower a binary interaction to its two masks. All members of every other block remain unmodified. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {p q r : Tree ι} {ts us vs : List (Tree ι)}

variable [DecidableEq ι]

def offer (p q : Tree ι) (i : ι) : Offer :=
  if i ∈ leaves p then .left else if i ∈ leaves q then .right else .silent

def merge (p q : Tree ι) := Handshake.duel (offer p q)

theorem selection (ok : (roots (p::q::ts)).Nodup)
    (a : x ∈ leaves p) (b : y ∈ leaves q) (f : Pick ts xs) (c : i ∈ x::y::xs) :
    offer p q i = Handshake.ends x y i := by
  simp only [roots,List.flatMap_cons,List.nodup_append] at ok
  have sub := f.inside
  unfold roots at sub
  simp only [offer,Handshake.ends]
  rcases List.mem_cons.mp c with rfl|e
  · simp [a]
  rcases List.mem_cons.mp e with rfl|mem
  · have no : i ∉ leaves p := fun t => ok.2.2 i t i (List.mem_append_left _ b) rfl
    have ne : i ≠ x := by grind
    simp [no,ne,b]
  have m := sub mem
  have no : i ∉ leaves p := fun t => ok.2.2 i t i (List.mem_append_right _ m) rfl
  have no' : i ∉ leaves q := fun t => ok.2.1.2.2 i t i m rfl
  grind

theorem interaction (ne : x ≠ y) :
    arrow (Handshake.duel (Handshake.ends x y)) i j = true ↔
      i = x ∧ j = y ∨ i = y ∧ j = x := by
  simp only [arrow,Handshake.duel,Handshake.ends]
  split <;> split <;> simp [veto] <;> grind

theorem joins (ok : (roots (p::q::ts)).Nodup) :
    Joins (merge p q) p q ts := by
  intro x a y b xs f
  have nod := ((f.cons b).cons a).distinct ok
  have ne : x ≠ y := by simp at nod; exact nod.1.1
  refine ⟨by simp,by simp,ne,?_,?_⟩
  · intro i c
    change offer p q i ≠ _ ↔ _
    rw [selection ok a b f c, Handshake.ends]
    split <;> simp <;> grind
  intro i c j d
  rw [←interaction ne]
  simp only [arrow,merge,Handshake.duel,selection ok a b f c,selection ok a b f d]

end Pinwheel.Collective.Cancel
