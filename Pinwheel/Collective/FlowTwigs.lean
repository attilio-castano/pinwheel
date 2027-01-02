import Pinwheel.Collective.FlowDecision
import Pinwheel.Collective.RectangleRows

/-! Replicate a roster once per pair of leaves. Each owner can be
assigned to either sibling so long as both siblings are represented. -/
namespace Pinwheel.Collective.Flow.Question

open Duplex Layers

variable {I V : Type} {g : List I} {x : I → V} {q : Plan I V}
  {d : Nat} {h : List Bool} {a : Bool} {ids : List (Bool × I)} {i : I}

def leaf (p : List Bool) (j : Bool × I) :=
  (p ++ [j.1],j.2)

def twig (ids : List (Bool × I)) (d : Nat) : Book I (List Bool × I) :=
  ⟨(cube d).flatMap (fun p => ids.map (leaf p)),Prod.snd,Prod.fst⟩

def Assign (ids : List (Bool × I)) (g : List I) :=
  ids.map Prod.snd = g ∧ ∀ a, ∃ i, (a,i) ∈ ids

theorem roots (m : (h,i) ∈ (twig ids d).ports) :
    ∃ p a, h = p ++ [a] ∧ p.length = d ∧ (a,i) ∈ ids := by
  obtain ⟨p,y,k⟩ := List.mem_flatMap.mp m
  obtain ⟨⟨a,j⟩,v,e⟩ := List.mem_map.mp k
  simp only [leaf,Prod.mk.injEq] at e
  exact ⟨p,a,e.1.symm,member.mp y,e.2 ▸ v⟩

theorem plant (u : h.length = d) (m : (a,i) ∈ ids) :
    (h ++ [a],i) ∈ (twig ids d).ports := by
  exact List.mem_flatMap.mpr ⟨h,member.mpr u,List.mem_map.mpr ⟨_,m,rfl⟩⟩

theorem pieces (u : h.length = d+1) : ∃ p a, h = p ++ [a] ∧ p.length = d := by
  have t : d < h.length := by omega
  refine ⟨h.take d,h[d],?_,by simp; omega⟩
  rw [←List.take_succ_eq_append_getElem t,←u,List.take_length]

theorem siblings (e : Assign ids g) : Enough (twig ids d) g q (d+1) := by
  constructor
  · rintro ⟨h,i⟩ m
    obtain ⟨_,_,_,_,k⟩ := roots m
    rw [←e.1]
    exact List.mem_map.mpr ⟨_,k,rfl⟩
  · rintro ⟨h,i⟩ m
    obtain ⟨p,a,rfl,u,_⟩ := roots m
    simp [twig,u]
  · intro h u
    obtain ⟨p,a,rfl,v⟩ := pieces u
    obtain ⟨i,m⟩ := e.2 a
    exact ⟨_,plant v m,rfl⟩
  intro h u j m v _
  rw [←e.1] at m
  obtain ⟨⟨a,i⟩,k,rfl⟩ := List.mem_map.mp m
  let p := h ++ List.replicate (d-h.length) false
  have w : p.length = d := by simp [p]; omega
  refine ⟨_,plant w k,rfl,?_⟩
  simp only [matchesAt,twig,p,List.append_assoc,List.take_left]

theorem width (e : Assign ids g) : (twig ids d).ports.length = 2^d*g.length := by
  rw [←e.1]
  simp [twig,List.length_flatMap,List.map_const',List.sum_replicate_nat,Rectangle.card]

theorem roster (i j : I) (l : List I) :
    Assign ((false,i)::(true,j)::l.map (Prod.mk false)) (i::j::l) := by
  constructor
  · simp [Function.comp_def]
  intro a
  cases a
  · exact ⟨i,by simp⟩
  exact ⟨j,by simp⟩

end Pinwheel.Collective.Flow.Question
