import Pinwheel.Collective.CancelMatch

/-! An optimal parity schedule is a binary reduction. The internal vertices are the actual interactions, in an admissible order. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full)
open Inhibit (Group)
open Handshake (free)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι}
  {p q r : Tree ι} {ts us vs : List (Tree ι)}

inductive Plan : List (Tree ι) → List (Action ι) → Tree ι → Prop where
  | endAt (r : Tree ι) : Plan [r] [] r
  | fuse {p q r : Tree ι} {ts us : List (Tree ι)} {w : List (Action ι)} {u : Action ι} :
    ts.Perm (p::q::us) → Joins u p q us → Plan (.node p q::us) w r → Plan ts (u::w) r

theorem Sharp.plan (h : Sharp w ts) : ∃ r, Plan ts w r := by
  induction w generalizing ts
  · have len := h.1
    match ts with
    | [r] => exact ⟨r,.endAt _⟩
    | [] | _::_::_ => simp at len
  rename_i u w ih
  obtain ⟨p,q,us,perm,e⟩ := h.factor
  obtain ⟨r,b⟩ := ih ((h.permute perm).contract e)
  exact ⟨r,.fuse perm e b⟩

theorem Plan.shape (h : Plan ts w r) : ts.length = w.length+1 ∧ (roots ts).Perm (leaves r) := by
  induction h
  · simp [roots]
  rename_i p q r ts us w u perm _ _ ih
  have first := perm.length_eq
  rw [contraction] at ih
  exact ⟨by simp at *; omega,(perm.flatMap_right leaves).trans ih.2⟩

theorem Edge.project (e : Edge u xs x y) (sub : ys ⊆ xs) (a : x ∈ ys) (b : y ∈ ys) :
    Edge u ys x y := by
  exact ⟨a,b,e.different,fun _ m => e.speakers _ (sub m),fun _ m _ n => e.links _ (sub m) _ (sub n)⟩

theorem Edge.even (e : Edge u xs x y) (sub : ys ⊆ xs) (nod : ys.Nodup) :
    (stage u ys).length % 2 = ys.length % 2 := by
  by_cases h : x ∈ ys ∧ y ∈ ys
  · have eq := (e.project sub h.1 h.2).cost nod
    omega
  rw [fixed (e.omit sub (by grind))]

theorem Edge.one (e : Edge u (x::y::xs) x y) (sub : ys ⊆ x::y::xs) :
    stage u ys ⊆ x::xs ∨ stage u ys ⊆ y::xs := by
  by_cases b : y ∈ stage u ys
  · right
    intro i m
    have mem := sub (shrinks u ys m)
    have back := (e.links _ e.b _ e.a).mpr (.inr ⟨rfl,rfl⟩)
    have miss := (member.mp m).2 y (shrinks u ys b)
    exact (List.mem_cons.mp mem).resolve_left (by grind)
  left
  intro i m
  have mem := sub (shrinks u ys m)
  simp at mem ⊢
  grind

theorem back (clean : (roots (p::q::ts)).Nodup) (e : Joins u p q ts)
    (h : Sharp w (.node p q::ts)) : Sharp (u::w) (p::q::ts) := by
  refine ⟨by have := h.1; simp at *; omega,clean,?_⟩
  intro ys f
  cases f with
  | cons a f =>
    cases f with
    | cons b g =>
      intro zs sub nod short
      have edge := e _ a _ b _ g
      have z : (stage u zs).Nodup := List.filter_sublist.nodup nod
      have next : correct w (stage u zs) := by
        rcases edge.one sub with first|second
        · exact three.mp (h.2.2 _ (g.cons (List.mem_append_left _ a))) _ first z
        exact three.mp (h.2.2 _ (g.cons (List.mem_append_right _ b))) _ second z
      rwa [correct,run,←edge.even sub nod]

theorem Plan.sharp (plan : Plan ts w r) (nod : (roots ts).Nodup) : Sharp w ts := by
  induction plan
  · refine ⟨rfl,nod,?_⟩
    intro xs pick ys sub nd _
    have len := nd.length_le_of_subset sub
    rw [pick.length] at len
    rw [correct,run,List.eq_nil_iff_length_eq_zero]
    simp at len
    omega
  rename_i p q r ts us w u perm j f ih
  have ordered := (perm.flatMap_right leaves).nodup nod
  have clean := ordered
  change (roots (p::q::us)).Nodup at clean
  rw [←contraction] at clean
  exact (back ordered j (ih clean)).permute perm.symm

theorem classification (nod : xs.Nodup) :
    Small w xs ∧ xs.length = w.length+1 ↔ ∃ r, Plan (units xs) w r := by
  constructor
  · rintro ⟨h,len⟩
    apply Sharp.plan
    refine ⟨by simp [units,len],by rwa [unit_roots],?_⟩
    intro ys f
    rwa [unique f]
  rintro ⟨r,e⟩
  have sh := e.sharp (by rwa [unit_roots])
  obtain ⟨ys,f⟩ := choose (units xs)
  have all := sh.2.2 _ f
  rw [unique f] at all
  exact ⟨all,by simpa [units] using sh.1⟩

end Pinwheel.Collective.Cancel
