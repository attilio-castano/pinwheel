import Pinwheel.Collective.CancelForest

/-! Reverse scan, exact cost and the final two-color instruction. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}
  {es : List (ι × ι)} {rho : ι → ι → Nat}
  {p : Forest ι}

variable [DecidableEq ι]

def scan (xs : List ι) : List (ι × ι) → Forest ι
  | [] => start xs
  | (a,b)::es =>
    let p := scan xs es
    if p.root a = p.root b then emit p a b else fuse p a b

theorem checked (nod : xs.Nodup) (s : symmetric rho) (ok : onSet xs es) (o : sorted rho es) :
    Valid xs rho es (scan xs es) := by
  induction es
  · exact initial nod rho
  rename_i e es ih
  obtain ⟨a,b⟩ := e
  have h := ih (fun i j r => ok i j (.tail _ r)) (List.pairwise_cons.mp o).2
  obtain ⟨left,right,ne⟩ := ok a b (.head _)
  rw [scan]
  split
  · exact h.emit s ne o (by assumption)
  exact h.fuse left right (by assumption)

omit [DecidableEq ι] in
theorem Valid.size (h : Valid xs rho es p) (all : complete xs es) (key : x ∈ xs) :
    p.marks.length = 1 := by
  have a := h.live x key
  have sub : p.marks ⊆ [p.root x] := by
    intro i m
    obtain ⟨mem,eq⟩ := h.exacts i m
    simp only [List.mem_singleton]
    by_cases ne : i = x
    · exact ne ▸ eq.symm
    exact eq.symm.trans (h.connects i x (all i mem x key ne))
  have := h.nod.length_le_of_subset sub
  have := List.length_pos_of_mem a
  simp at *
  omega

omit [DecidableEq ι]

def cut (p : Forest ι) := Handshake.duel fun i => if p.color i then .left else .right

def endAt (p : Forest ι) := p.word ++ [cut p]

theorem cut_time (d : p.color i ≠ p.color j) :
    time [cut p] i j = 0 := by
  simp only [cut,time,conflict,arrow,Handshake.duel]
  by_cases e : p.color i = true <;> by_cases f : p.color j = true <;>
    simp [e,f,veto] at *

theorem Valid.done (h : Valid xs rho es p) (all : complete xs es) :
    fullSet (endAt p) xs := by
  intro i a j b ne
  rw [endAt,time_append,List.length_append]
  split
  · simp; omega
  rename_i no
  have neq := (h.paint i j (all i a j b ne)).resolve_left no
  rw [cut_time neq]
  simp

theorem Valid.dual (h : Valid xs rho es p) : duels (endAt p) := by
  intro u m
  rcases List.mem_append.mp m with e|e
  · exact h.masks u e
  obtain rfl := List.mem_singleton.mp e
  exact ⟨_,rfl⟩

theorem Valid.cost_eq (h : Valid xs rho es p) (all : complete xs es) (key : x ∈ xs) :
    (endAt p).length+xs.length = es.length+2 := by
  have := h.cost
  have := h.size all key
  simp [endAt]
  omega

theorem Valid.respects (h : Valid xs rho es p) (all : complete xs es)
    (d : Triple xs x y z) (e : sooner rho x y z) : first (endAt p) x y z := by
  exact h.priority.finish all (h.done all) d e

end Pinwheel.Collective.Cancel
