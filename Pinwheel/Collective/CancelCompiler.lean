import Pinwheel.Collective.CancelMask

/-! Expand any chosen binary tree in postorder. The shape is a certificate of optimal length. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {p q r : Tree ι} {ts us vs : List (Tree ι)}

theorem Plan.permute (h : Plan ts w r) (e : us.Perm ts) : Plan us w r := by
  cases h
  · rw [List.perm_singleton.mp e]
    exact .endAt _
  rename_i joined perm tail
  exact .fuse (e.trans perm) joined tail

theorem unit_prefix (p : Tree ι) (ts : List (Tree ι)) :
    roots (units (leaves p) ++ ts) = roots (p::ts) := by
  rw [roots,List.flatMap_append]
  rw [show List.flatMap leaves (units (leaves p)) = leaves p from unit_roots _]
  rfl

theorem clean_perm (ok : (roots ts).Nodup) (e : ts.Perm us) : (roots us).Nodup := by
  exact (e.flatMap_right leaves).nodup ok

variable [DecidableEq ι]

def compile : Tree ι → List (Action ι)
  | .leaf _ => []
  | .node p q => compile p ++ (compile q ++ [merge p q])

theorem compiler (p : Tree ι) : held (compile p) := by
  induction p
  · simp [held,compile]
  rename_i p q ih jh
  intro u hu
  simp [compile] at hu
  rcases hu with a|a|rfl
  · exact ih _ a
  · exact jh _ a
  rfl

theorem expand (plan : Plan (p::ts) w r) (clean : (roots (p::ts)).Nodup) :
    Plan (units (leaves p) ++ ts) (compile p ++ w) r := by
  induction p generalizing ts w
  · exact plan
  rename_i p q ih jh
  rw [contraction] at clean
  have fuse : Plan (p::q::ts) (merge p q::w) r := .fuse (.refl _) (joins clean) plan
  have flip : (q::p::ts).Perm (p::q::ts) := .swap _ _ _
  have key := jh (fuse.permute flip) (clean_perm clean flip.symm)
  have moved : (units (leaves q) ++ p::ts).Perm (p::(units (leaves q) ++ ts)) := List.perm_middle
  have valid : (roots (units (leaves q) ++ p::ts)).Nodup := by
    rw [unit_prefix]
    exact clean_perm clean flip.symm
  have first := ih (key.permute moved.symm) (clean_perm valid moved)
  simpa [units,leaves,compile] using first

theorem certified (r : Tree ι) (nod : (leaves r).Nodup) :
    Plan (units (leaves r)) (compile r) r := by
  simpa using expand (.endAt r) (by simpa [roots] using nod)

theorem optimal (r : Tree ι) (nod : (leaves r).Nodup) :
    held (compile r) ∧ (leaves r).length = (compile r).length+1 ∧
    ∀ ys ⊆ leaves r, ys.Nodup → (run (compile r) ys).length = ys.length % 2 := by
  obtain ⟨h,len⟩ := (classification nod).mpr ⟨r,certified r nod⟩
  exact ⟨compiler r,len,fun ys sub => (h.restrict sub).count⟩

end Pinwheel.Collective.Cancel
