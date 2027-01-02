import Pinwheel.Collective.CancelTree

/-! A minimum program must pair two entire blocks on its next slot. A speaker knows only its own identity. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {p q r : Tree ι} {ts us vs : List (Tree ι)}

def Sharp (w : List (Action ι)) (ts : List (Tree ι)) : Prop :=
  ts.length = w.length + 1 ∧ (roots ts).Nodup ∧ ∀ xs, Pick ts xs → Small w xs

def Joins (u : Action ι) (p q : Tree ι) (ts : List (Tree ι)) :=
  ∀ x ∈ leaves p, ∀ y ∈ leaves q, ∀ xs, Pick ts xs → Edge u (x::y::xs) x y

theorem Sharp.permute (h : Sharp w ts) (e : ts.Perm us) : Sharp w us := by
  refine ⟨e.length_eq.symm.trans h.1,(e.flatMap_right leaves).nodup h.2.1,?_⟩
  intro ys p
  obtain ⟨xs,f,g⟩ := p.permute e.symm
  exact (h.2.2 xs f).restrict g.subset

theorem Sharp.first (h : Sharp (u::w) ts) (f : Pick ts xs) : ∃ x y, Edge u xs x y := by
  exact (h.2.2 xs f).first (f.distinct h.2.1) (f.length.trans h.1)

theorem Edge.locate (e : Edge u xs i j) (a : x = i ∨ x = j) (b : y = i ∨ y = j)
    (ne : x ≠ y) : Edge u xs x y := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | contradiction | exact e | exact e.flip

theorem Edge.rest (e : Edge u (x::y::xs) x y) (nod : (x::y::xs).Nodup) :
    ∀ i ∈ xs, u.offer i = .silent := by
  intro i a
  have o := e.speakers i (by simp [a])
  simp at nod
  grind

theorem Sharp.quiet (h : Sharp (u::w) (p::q::ts))
    (active : ∃ x ∈ leaves p, ∃ y ∈ leaves q, u.offer x ≠ .silent ∧ u.offer y ≠ .silent)
    (f : Pick ts xs) : ∀ i ∈ xs, u.offer i = .silent := by
  obtain ⟨x,a,y,b,sx,sy⟩ := active
  have fs := (f.cons b).cons a
  have nod := fs.distinct h.2.1
  have ne : x ≠ y := by simp at nod; exact nod.1.1
  obtain ⟨i,j,e⟩ := h.first fs
  have xy := e.locate ((e.speakers x (by simp)).mp sx) ((e.speakers y (by simp)).mp sy) ne
  exact xy.rest nod

theorem Sharp.join (h : Sharp (u::w) (p::q::ts))
    (active : ∃ x ∈ leaves p, ∃ y ∈ leaves q, u.offer x ≠ .silent ∧ u.offer y ≠ .silent) :
    Joins u p q ts := by
  intro x a y b xs f
  obtain ⟨i,j,e⟩ := h.first ((f.cons b).cons a)
  have cut := h.quiet active f
  have small (k : ι) (m : k = i ∨ k = j) : k = x ∨ k = y := by
    have mem : k ∈ x::y::xs := by rcases m with rfl|rfl; exact e.a; exact e.b
    have := (e.speakers k mem).mpr m
    simp at mem
    grind
  have left := small i (.inl rfl)
  have right := small j (.inr rfl)
  have ne := e.different
  rcases left with rfl|rfl <;> rcases right with rfl|rfl <;>
    first | contradiction | exact e | exact e.flip

theorem Sharp.factor (h : Sharp (u::w) ts) :
    ∃ p q us, ts.Perm (p::q::us) ∧ Joins u p q us := by
  obtain ⟨xs,f⟩ := choose ts
  obtain ⟨x,y,e⟩ := h.first f
  obtain ⟨p,rs,ys,order,a,r,ph⟩ := f.take e.a
  have b : y ∈ ys := (List.mem_cons.mp (ph.subset e.b)).resolve_left e.different.symm
  obtain ⟨q,us,zs,order₂,c,_,_⟩ := r.take b
  have pr := order.trans (order₂.cons p)
  exact ⟨_,_,_,pr,(h.permute pr).join
    ⟨x,a,y,c,(e.speakers _ e.a).mpr (.inl rfl),(e.speakers _ e.b).mpr (.inr rfl)⟩⟩

theorem contraction (p q : Tree ι) (ts : List (Tree ι)) :
    roots (.node p q::ts) = roots (p::q::ts) := by
  simp [roots,leaves]

theorem Sharp.contract (h : Sharp (u::w) (p::q::ts)) (e : Joins u p q ts) :
    Sharp w (.node p q::ts) := by
  refine ⟨by have := h.1; simp at *; omega,by rw [contraction]; exact h.2.1,?_⟩
  intro ys f
  cases f with
  | @cons _ _ i zs mem rest =>
    simp [leaves] at mem
    rcases mem with a|b
    · obtain ⟨y,b⟩ := has q
      have yes := (rest.cons b).cons a
      have nod := yes.distinct h.2.1
      have sub : i::zs ⊆ i::y::zs := by simp
      have no : y ∉ i::zs := by simp at nod; simp; grind
      exact (h.2.2 _ yes).tail sub ((e i a y b zs rest).omit sub (.inr no))
    · obtain ⟨x,a⟩ := has p
      have yes := (rest.cons b).cons a
      have sub : i::zs ⊆ x::i::zs := List.subset_cons_of_subset x (List.Subset.refl _)
      have no := (List.nodup_cons.mp (yes.distinct h.2.1)).1
      exact (h.2.2 _ yes).tail sub ((e x a i b zs rest).omit sub (.inl no))

end Pinwheel.Collective.Cancel
