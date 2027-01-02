import Pinwheel.Collective.FlowExact
import Pinwheel.Collective.FlowSealed

/-! Program an arbitrary deletion-only transformation with exactly one
site per logical bit. No permanently available reference is needed. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex

variable {ι : Type} {g : List ι} {i : ι} [DecidableEq ι] {x k : Mask ι} {is : List ι} {f : Mask ι → Mask ι}

def shrinking (f : Mask ι → Mask ι) := ∀ z j, z j = false → f z j = false

def changeRow (g : List ι) (f : Mask ι → Mask ι) (x k : Mask ι) :=
  if matchesSet g k x then f k else x

def rewriteRow (g : List ι) (f : Mask ι → Mask ι) (k : Mask ι) :=
  guard (isolate g k) [] (opposite (f k))

theorem legal_row : sealedA (rewriteRow g f k) := by
  intro a h
  simp [rewriteRow,guard,close] at h
  rcases h with ⟨q,_,rfl⟩|rfl <;> rfl

theorem shrinks (c : Covers g) (d : g.Nodup) (h : shrinking f) :
    finish g (enroll x) (rewriteRow g f k) = enroll (changeRow g f x k) := by
  have l : lock ([] : List (Action ι)) := by simp [lock]
  have t : temporary ([] : List (Action ι)) := by simp [temporary]
  rw [rewriteRow,Screen.guard,finish_append,exact_set c d,changeRow]
  cases e : matchesSet g k x
  · exact rolled c l
  have p := (matches_iff c).mp e
  subst x
  change finish g (enroll k) _ = enroll (f k)
  rw [close_result c l t]
  congr 1
  funext j
  have u : enabled (finish g (enroll k) []) j = k j := congrFun enter j
  rw [u,opposite]
  have := h k j
  cases v : k j <;> simp_all

theorem row_cost : (rewriteRow g f k).length ≤ g.length + 3 := by
  have h := isolate_cost (g:=g) (k:=k)
  have e := List.length_filter_le k g
  simp [rewriteRow,Screen.guard,Screen.close]
  omega

open Colors

variable {n : Nat} {z : SetOf n} {m : SetOf n → SetOf n} {rs : List (SetOf n)}

def remove (m : SetOf n → SetOf n) := (rows n).flatMap (rewriteRow (List.finRange n) m)

theorem passes (u : z ∉ rs) : rs.foldl (changeRow (List.finRange n) m) z = z := by
  induction rs
  · rfl
  rename_i t rs ih
  simp only [List.mem_cons,not_or] at u
  rw [List.foldl_cons,changeRow,if_neg (mt (matches_iff List.mem_finRange).mp u.1),ih u.2]

theorem once (h : shrinking m) (o : rs.Pairwise More) (e : z ∈ rs) :
    rs.foldl (changeRow (List.finRange n) m) z = m z := by
  induction rs
  · contradiction
  rename_i t rs ih
  obtain ⟨p,o⟩ := List.pairwise_cons.mp o
  rw [List.foldl_cons,changeRow]
  rcases List.mem_cons.mp e with rfl|e
  · rw [if_pos ((matches_iff List.mem_finRange).mpr rfl)]
    apply passes
    intro u
    obtain ⟨j,a,b⟩ := p _ u
    simp [h _ j a] at b
  have ne : z ≠ t := by
    obtain ⟨j,a,b⟩ := p _ e
    grind
  rw [if_neg (mt (matches_iff List.mem_finRange).mp ne)]
  exact ih o e

theorem transform (h : shrinking m) :
    Moves (List.finRange n) (enroll z) (remove m) (enroll (m z)) := by
  have a : ∀ u ∈ rows n, ∀ y, Moves (List.finRange n) (enroll y)
      (rewriteRow (List.finRange n) m u) (enroll (changeRow (List.finRange n) m y u)) := by
    intro t _ y
    exact ordered_move (fun _ v => .inl (legal_row _ v))
      (shrinks List.mem_finRange (List.nodup_finRange _) h)
  have p := Moves.fold (x:=z) (embed:=enroll) (compile:=rewriteRow (List.finRange n) m)
    (step:=changeRow (List.finRange n) m) a
  rw [once h (order n) (enumerate z)] at p
  exact p

theorem length_remove : (remove m).length ≤ 2^n*(n+3) := by
  suffices e : ∀ l : List (SetOf n), (l.flatMap (rewriteRow (List.finRange n) m)).length ≤
      l.length*(n+3) by simpa only [remove,Colors.size] using e (rows n)
  intro l
  induction l
  · simp
  rename_i k l ih
  have c := row_cost (f:=m) (g:=List.finRange n) (k:=k)
  rw [List.length_finRange] at c
  rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
  omega

theorem no_helpers : (∃ w, sealedA w ∧ ∀ y,
    Moves (List.finRange n) (enroll y) w (enroll (m y))) ↔ shrinking m := by
  constructor
  · rintro ⟨w,q,v⟩ y j h
    obtain ⟨r,e,fin⟩ := v y
    have ok : Valid w := fun _ b => .inl (q _ b)
    have a := (ordered_macro (g:=List.finRange n) (s:=enroll y) ok) _ decode_encode
    rw [e _ decode_encode] at a
    have p := permanent (s:=enroll y) (j:=j) q (List.finRange n) (by simp [enroll,showAt,h])
    rw [finish,←a,fin] at p
    simpa [enroll,showAt,nobody] using p
  intro h
  refine ⟨remove m,?_,fun _ => transform h⟩
  intro a k
  obtain ⟨_,_,t⟩ := List.mem_flatMap.mp k
  exact legal_row _ t

end Pinwheel.Collective.Flow.Screen
