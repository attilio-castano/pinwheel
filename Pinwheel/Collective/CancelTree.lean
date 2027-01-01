import Pinwheel.Collective.CancelThree

/-! A forest represents a family of states. At most one member of each block is currently live. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}

inductive Tree (ι : Type) where
  | leaf (i : ι)
  | node (p q : Tree ι)
  deriving Repr

def leaves : Tree ι → List ι
  | .leaf i => [i]
  | .node p q => leaves p ++ leaves q

def roots (ts : List (Tree ι)) := ts.flatMap leaves

def units (xs : List ι) := xs.map Tree.leaf

inductive Pick : List (Tree ι) → List ι → Prop where
  | nil : Pick [] []
  | cons {t : Tree ι} {ts : List (Tree ι)} {i : ι} {xs : List ι} :
    i ∈ leaves t → Pick ts xs → Pick (t::ts) (i::xs)

variable {p q r : Tree ι} {ts us vs : List (Tree ι)}

theorem has (p : Tree ι) : ∃ i, i ∈ leaves p := by
  induction p
  · simp [leaves]
  rename_i p q ih _
  obtain ⟨i,e⟩ := ih
  exact ⟨i,List.mem_append_left _ e⟩

theorem choose (ts : List (Tree ι)) : ∃ xs, Pick ts xs := by
  induction ts
  · exact ⟨[],.nil⟩
  rename_i p ts ih
  obtain ⟨i,e⟩ := has p
  obtain ⟨xs,h⟩ := ih
  exact ⟨_,h.cons e⟩

theorem Pick.length (h : Pick ts xs) : xs.length = ts.length := by
  induction h <;> simp_all

theorem Pick.inside (h : Pick ts xs) : xs ⊆ roots ts := by
  induction h
  · simp
  rename_i p ts i xs m _ ih
  intro j hj
  rcases List.mem_cons.mp hj with rfl|mem
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ (ih mem)

theorem Pick.distinct (h : Pick ts xs) (ok : (roots ts).Nodup) : xs.Nodup := by
  induction h
  · simp
  rename_i p ts i xs a f ih
  rw [show roots (p::ts) = leaves p ++ roots ts by rfl,List.nodup_append] at ok
  apply List.nodup_cons.mpr
  exact ⟨fun m => ok.2.2 i a i (f.inside m) rfl,ih ok.2.1⟩

theorem Pick.permute (e : ts.Perm us) (f : Pick ts xs) :
    ∃ ys, Pick us ys ∧ xs.Perm ys := by
  induction e generalizing xs
  · exact ⟨xs,f,.refl _⟩
  · rename_i p ts us e ih
    cases f with
    | cons a b =>
      obtain ⟨ys,h,g⟩ := ih b
      exact ⟨_,h.cons a,.cons _ g⟩
  · cases f with
    | cons a b =>
      cases b with
      | cons c d => exact ⟨_,(d.cons a).cons c,.swap _ _ _⟩
  rename_i _ _ _ _ _ ih₁ ih₂
  obtain ⟨_,a,b⟩ := ih₁ f
  obtain ⟨ys,c,d⟩ := ih₂ a
  exact ⟨ys,c,b.trans d⟩

theorem Pick.take (h : Pick ts xs) (a : x ∈ xs) :
    ∃ p us ys, ts.Perm (p::us) ∧ x ∈ leaves p ∧ Pick us ys ∧ xs.Perm (x::ys) := by
  induction h
  · simp at a
  rename_i p ts i xs m f ih
  rcases List.mem_cons.mp a with rfl|b
  · exact ⟨_,_,_,.refl _,m,f,.refl _⟩
  obtain ⟨q,us,ys,perm,key,sel,ordered⟩ := ih b
  exact ⟨q,p::us,i::ys,(perm.cons p).trans (.swap _ _ _),key,
    sel.cons m,(ordered.cons i).trans (.swap _ _ _)⟩

theorem unit_roots (xs : List ι) : roots (units xs) = xs := by
  induction xs <;> simp_all [roots,units,leaves]

theorem unique (h : Pick (units xs) ys) : ys = xs := by
  induction xs generalizing ys
  · cases h; rfl
  rename_i i xs ih
  cases h with
  | cons a b =>
    simp [leaves] at a
    rw [a,ih b]

end Pinwheel.Collective.Cancel
