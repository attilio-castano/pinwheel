import Pinwheel.Collective.FlowTwigs

/-! Specialize any adaptive product protocol to fixed per-site scripts.
A single terminal vote can implement the decoder. Dense leaf coverage
has a sharp width for these path certificates. -/
namespace Pinwheel.Collective.Flow.Question

open Duplex Layers

variable {I V : Type} {g : List I} {x : I → V} {q : Plan I V}
  {d : Nat} {h : List Bool} {a : Bool} {ids : List (Bool × I)} {i : I}
  {S : Type} {b : Book I S}

def grid (l : List (List Bool)) (g : List I) :=
  l.flatMap (fun p => g.map (Prod.mk p))

theorem unique_grid {l : List (List Bool)} (h : l.Nodup) (e : g.Nodup) :
    (grid l g).Nodup := by
  induction l
  · exact List.nodup_nil
  rename_i p l ih
  obtain ⟨u,v⟩ := List.nodup_cons.mp h
  rw [grid,List.flatMap_cons,List.nodup_append]
  refine ⟨?_,ih v,?_⟩
  · simpa [List.nodup_iff_pairwise_ne,List.pairwise_map] using e
  intro y m k
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  rintro w rfl
  obtain ⟨z,c,t⟩ := List.mem_flatMap.mp w
  simp at t
  grind

theorem dense (e : Enough b g q (d+1)) (k : g.Nodup)
    (all : ∀ p ∈ cube d, ∀ i ∈ g, ∃ v, q p i v = true) :
    2^d*g.length ≤ b.ports.length := by
  let projection := fun j => ((b.label j).take d,b.owner j)
  have s : grid (cube d) g ⊆ b.ports.map projection := by
    intro t m
    obtain ⟨p,w,u⟩ := List.mem_flatMap.mp m
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp u
    obtain ⟨v,h⟩ := all p w i r
    have z := member.mp w
    obtain ⟨j,l,b₁,b₂⟩ := e.voters p (by omega) i r v h
    rw [matchesAt,z] at b₂
    exact List.mem_map.mpr ⟨j,l,Prod.ext b₂ b₁⟩
  have a := (unique_grid (unique d) k).length_le_of_subset s
  simpa [grid,List.length_flatMap,List.map_const',List.sum_replicate_nat,Rectangle.card] using a

theorem fixed_program {f : (I → V) → Bool}
    (h : Heard g (d+1) f) (e : Assign ids g) :
    let b := twig ids d
    b.ports.length = 2^d * g.length ∧
    ∃ (w : List (Local (List Bool × I) V)) (v : List Bool × I → Bool),
      ∀ x, let ops := schedule (x ∘ b.owner) w
           Valid (Flow.ask ops v) ∧ (Flow.ask ops v).length = 2*(d+1)+1 ∧
             residual b.ports ops v = f x := by
  obtain ⟨q,out,k⟩ := h
  refine ⟨width e,script (twig ids d) q 0 (d+1),read (twig ids d) out,fun x => ?_⟩
  simp only [private_inputs]
  exact ⟨ask_valid valid,by simp [Flow.ask,length],(resolves (siblings e)).trans (k x)⟩

end Pinwheel.Collective.Flow.Question
