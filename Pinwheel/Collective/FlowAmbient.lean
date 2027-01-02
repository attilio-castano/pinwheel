import Pinwheel.Collective.FlowPopulation
import Pinwheel.Collective.FlowRosterState

/-! Use one role per named participant and two for everybody else.
A command can distinguish roles but never the two states of a bystander. -/
namespace Pinwheel.Collective.Flow.Copy

open Duplex Screen

def tag (f : α → Option ι) (x : Mask α) (j : α) : ι ⊕ Bool :=
  match f j with
  | some i => .inl i
  | none => .inr (x j)

def forgetBit : ι ⊕ Bool → Option ι := Sum.elim some (fun _ => none)
def sample (z : Mask ι) : Mask (ι ⊕ Bool) := Sum.elim z id

def panel (g : List ι) (extra : Bool → Bool) : List (ι ⊕ Bool) :=
  g.map Sum.inl ++ ([false,true].filter extra).map Sum.inr

def covers (q : List α) (f : α → Option ι) :=
  ∀ i, ∃ j ∈ q, f j = some i

def agrees (f : α → Option ι) (x : Mask α) (z : Mask ι) :=
  ∀ j i, f j = some i → x j = z i

variable {α ι : Type} {f : α → Option ι} {g : List ι} {q : List α}
  {x y : Mask α} {z t : Mask ι} {j : α} {w : List (Action (Option ι))}

theorem classify (c : Covers g) (r : covers q f) (x : Mask α) :
    ∃ extra, image q (tag f x) (panel g extra) := by
  let extra := fun b => q.any fun j => (f j).isNone && x j == b
  refine ⟨extra,?_⟩
  intro i
  cases i
  · rename_i k
    obtain ⟨j,m,e⟩ := r k
    have a : ∃ j ∈ q, tag f x j = Sum.inl k := ⟨j,m,by simp [tag,e]⟩
    simp [a,panel,c k]
  rename_i b
  have a (j : α) : tag f x j = Sum.inr b ↔ f j = none ∧ x j = b := by
    cases v : f j <;> simp [tag,v]
  cases b <;> simp [a,panel,extra]

theorem project : forgetBit (tag f x j) = f j := by
  cases e : f j <;> simp [tag,forgetBit,e]

theorem represent (p : agrees f y t) (h : ∀ j, f j = none → y j = x j) :
    enroll (sample t) ∘ tag f x = enroll y := by
  funext j
  have m : sample t (tag f x j) = y j := by
    cases e : f j with
    | some i => simp [tag,e,sample,p j i e]
    | none => simp [tag,e,sample,h j e]
  simp [enroll,showAt,m,nobody]

theorem sameMasks : (w.map (action forgetBit)).map (action (tag f x)) = w.map (action f) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  simp [action,funext_iff,project]

def localCheck (g : List ι) (w : List (Action (Option ι))) (z t : Mask ι) :=
  ∀ extra, ∃ r, Realizes (panel g extra) (enroll (sample z))
    (w.map (action forgetBit)) r ∧
    ∀ i ∈ panel g extra, r.finish i = enroll (sample t) i

theorem lift (a : Covers g) (b : Covers q) (c : covers q f)
    (p : agrees f x z) (r : agrees f y t) (h : ∀ j, f j = none → y j = x j)
    (k : localCheck g w z t) : Moves q (enroll x) (w.map (action f)) (enroll y) := by
  obtain ⟨extra,u⟩ := classify a c x
  obtain ⟨report,m,e⟩ := k extra
  have l := copy u m
  rw [sameMasks,represent p (fun _ _ => rfl)] at l
  refine ⟨_,l,?_⟩
  rw [←represent r h]
  funext j
  exact e _ ((u _).mpr ⟨j,b j,rfl⟩)

end Pinwheel.Collective.Flow.Copy
