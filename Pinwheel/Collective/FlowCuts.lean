import Pinwheel.Collective.FlowCircle

/-! A compiler for every Boolean question allowed by the arc invariant.
The witnesses cost at most three further contacts. True means off. -/
namespace Pinwheel.Collective.Flow.Circle

open Duplex

variable {f : Phase → Bool}

private def l : Pair := ⟨true,false⟩
private def r : Pair := ⟨false,true⟩

private def enter : Contact := ⟨l,empty,l⟩
private def retain : Contact := ⟨full,empty,r⟩

def query : Bool → Bool → Bool → Bool → List Contact
  | false, false, false, false => [⟨empty,empty,empty⟩]
  | false, false, false, true  => [⟨empty,r,empty⟩]
  | false, false, true,  false => [⟨l,empty,empty⟩,cross]
  | false, false, true,  true  => [cross]
  | false, true,  false, false => [retain,cross,enter]
  | false, true,  true,  false => [release]
  | false, true,  true,  true  => []
  | true,  false, false, false => [⟨empty,full,empty⟩,cross,enter]
  | true,  false, false, true  => [release,cross,enter]
  | true,  false, true,  true  => [retain,cross]
  | true,  true,  false, false => [cross,enter]
  | true,  true,  false, true  => [enter,cross,enter]
  | true,  true,  true,  false => [enter]
  | true,  true,  true,  true  => [⟨l,r,l⟩]
  | _, _, _, _ => []   -- alternating

def ask (f : Phase → Bool) := query (f .live) (f .a4) (f .a5) (f .b6)

theorem Arc.ask (h : Arc f) : observe (Circle.ask f) = f ∧ (Circle.ask f).length ≤ 3 := by
  unfold Circle.ask
  unfold Arc at h
  rcases h with ⟨e,k⟩
  cases h₀ : f .live <;> cases h₄ : f .a4 <;> cases h₅ : f .a5 <;> cases h₆ : f .b6
  all_goals first | (refine ⟨?_,by decide +kernel⟩; funext s; cases s <;>
    simp only [←e,h₀,h₄,h₅,h₆] <;> rfl) | grind

theorem observable_iff : (∃ w, observe w = f) ↔ Arc f := by
  constructor
  · rintro ⟨w,rfl⟩; exact arc_observe w
  exact fun h => ⟨ask f,h.ask.1⟩

end Pinwheel.Collective.Flow.Circle
