import Pinwheel.Collective.CancelExtend

/-! Follow a sequence of overlapping triples. The observed choices force a strict time increase at each turn. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {a b c : ι} {n m : Nat}

variable [DecidableEq ι]

def demand (xs : List ι) (w : List (Action ι)) (x y : ι) :=
  ∀ v, fullSet v xs → sufficesFor w v xs → time v x y + worst xs.length ≤ v.length

omit [DecidableEq ι] in
theorem climb (path : (xs++[y]).Pairwise (first v x)) (endAt : first v x y z)
    (head : xs++[y] = i::ys) :
    time v x i + (xs.length+1) ≤ time v z y := by
  cases xs
  · simp at head
    rw [comm v z y,←head.1]
    exact endAt.2
  rename_i j xs
  rw [List.cons_append,List.pairwise_cons] at path
  obtain ⟨k,a,h⟩ := height path.2 endAt
  have e := (path.1 k a).1
  rw [List.cons_append,List.cons.injEq] at head
  rw [←head.1,List.length_cons]
  omega

omit [DecidableEq ι] in
theorem carry (ctx : (x::xs).Nodup) (sub : x::xs ⊆ ys)
    (chain : xs.Pairwise (first w x)) (obs : sufficesFor w v ys) :
    xs.Pairwise (first v x) := by
  have q := List.nodup_cons.mp ctx
  have ne : xs.Pairwise (fun a b => a ≠ b) := q.2
  have d := chain.and ne
  apply d.imp_of_mem
  intro i j a b h
  exact obs x i j ⟨sub (.head _),sub (.tail _ a),sub (.tail _ b),
    (by grind),(by grind),h.2⟩ h.1

theorem ramp (nod : (x::z::xs).Nodup) (reorder : xs.Perm (ys++[y]))
    (s : sufficesFor (extend x z (ys++[y]) w) v (x::z::xs))
    (head : ys++[y] = i::zs) :
    time v x i + xs.length ≤ time v z y := by
  have nd := ((reorder.cons z).cons x).nodup nod
  have h : (x::(ys++[y])).Nodup := by simp at nd; simp [nd]
  have sub : x::(ys++[y]) ⊆ x::z::xs :=
    (reorder.symm.cons x).subset.trans (by simp)
  have path := carry h sub (advance h (w++[single x z])) s
  have m : y ∈ xs := reorder.symm.subset (by simp)
  have skip : first (extend x z (ys++[y]) w) x y z := by
    have q : (x::ys).Nodup := by simp [List.nodup_append] at nd; simp [nd]
    unfold extend sweep
    rw [List.map_append,List.append_assoc]
    apply turn (xs:=ys) q <;> simp at nd <;> grind
  have yFound : Triple (x::z::xs) x y z := by simp [Triple,m]; simp at nod; grind
  have c := climb path (s x y z yFound skip) head
  rwa [reorder.length_eq,List.length_append,List.length_singleton]

end Pinwheel.Collective.Cancel
