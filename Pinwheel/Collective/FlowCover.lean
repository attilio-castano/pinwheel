import Pinwheel.Collective.FlowTap
import Pinwheel.Collective.FlowLanes

/-! What any controller could learn from a scalar meter and a passive bank of sites. -/
namespace Pinwheel.Collective.Flow.Cover

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {s t : Phase}

structure Job (ι : Type) where
  mask : Pair
  listen : ι → Pair

abbrev Frame (ι : Type) := Job ι × Pair

def yesA : Pair := ⟨true,false⟩
def yesB : Pair := ⟨false,true⟩
def exclusive (f : Pair) := f.left ≠ f.right

def Valid (w : List (Frame ι)) := ∀ x ∈ w, exclusive x.2

def score (w : List (Frame ι)) :=
  (w.map fun x => (meets x.1.mask x.2).toNat).sum

def taps (i : ι) (w : List (Frame ι)) :=
  w.map fun x => Contact.mk x.2 full (x.1.listen i)

def finish (i : ι) (s : Phase) (w : List (Frame ι)) := follow s (taps i w)
def cost (i : ι) (s : Phase) (w : List (Frame ι)) := Tap.bill s (taps i w)

def Same (i : ι) (s t : Phase) (w v : List (Frame ι)) :=
  reduce (finish i s w) = reduce (finish i t v) ∧ cost i s w = cost i t v

def Solves (g : List ι) (l : List (Job ι)) :=
  ∀ ⦃w v : List (Frame ι)⦄,
    w.map Prod.fst = l → v.map Prod.fst = l →
    score w = score v → (∀ i ∈ g, Same i .live .live w v) → Valid w → Valid v

def advance (i : ι) (s : Phase) (x : Frame ι) := update s x.2 full (x.1.listen i)
def spent (w : List (Frame ι)) (i : ι) := off (finish i .live w)
def hit (x : Frame ι) (i : ι) := off (advance i .live x)

variable {w u v : List (Frame ι)} {x y : Frame ι}
  {l : List (Job ι)} {z : Job ι}

theorem valid_cons : Valid (x::w) ↔ exclusive x.2 ∧ Valid w := by
  simp [Valid]

theorem valid_append : Valid (w++v) ↔ Valid w ∧ Valid v := by
  simp [Valid,or_imp,forall_and]

theorem score_append : score (w++v) = score w + score v := by
  simp [score]

theorem cons : finish i s (x::w) = finish i (advance i s x) w := by
  rfl

theorem price : cost i s (x::w) = (off (advance i s x)).toNat + cost i (advance i s x) w := by
  rfl

theorem sequence : finish i s (w++v) = finish i (finish i s w) v := by
  induction w generalizing s
  · rfl
  rw [List.cons_append,cons,cons]
  apply_assumption

theorem charges : cost i s (w++v) = cost i s w + cost i (finish i s w) v := by
  induction w generalizing s
  · exact (Nat.zero_add _).symm
  rename_i x w ih
  rw [List.cons_append,price,price,cons,ih,Nat.add_assoc]

theorem Same.prepend (e : Same i (finish i s u) (finish i s u) w v) :
    Same i s s (u++w) (u++v) := by
  simp [Same,sequence,charges,e.1,e.2]

theorem off_hold (h : hold s = hold t) : off s = off t := by
  cases s <;> cases t <;> first | rfl | contradiction

theorem Same.next (eq : hold (advance i s x) = hold (advance i t y))
    (h : Same i (advance i s x) (advance i t y) w v) : Same i s t (x::w) (y::v) := by
  rw [Same,cons,cons,price,price,off_hold eq,h.1,h.2]
  exact ⟨rfl,rfl⟩

theorem advance_spent :
    off (advance i s x) = (off s || hit x i) := by
  rcases x with ⟨u,a,b⟩
  cases s <;> cases a <;> cases b <;> rfl

theorem more : spent (w++[x]) i = (spent w i || hit x i) := by
  rw [spent,sequence,cons]
  exact advance_spent

theorem equal_step (h : hold s = hold t) : hold (advance i s x) = hold (advance i t x) := by
  cases s <;> cases t <;> first | rfl | contradiction | grind [advance,update,hold,full]

theorem aligned_last (h : hold s = hold t) (a : x.2.left = false) :
    reduce (advance i s x) = reduce (advance i t x) := by
  cases s <;> cases t <;> first | rfl | contradiction | grind [advance,update,hold,reduce,full]

theorem equal_end (h : hold s = hold t) :
    Same i s t (w ++ [(z,yesB)]) (w ++ [(z,yesB)]) := by
  induction w generalizing s t
  · exact Same.next (equal_step h) ⟨aligned_last h (by rfl),rfl⟩
  rename_i x w ih
  rw [List.cons_append]
  exact Same.next (equal_step h) (ih (equal_step h))

end Pinwheel.Collective.Flow.Cover
