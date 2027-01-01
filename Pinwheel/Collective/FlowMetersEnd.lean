import Pinwheel.Collective.FlowMetersNeed

/-! Two jobs charging just B can exchange a vote after the last listener has been spent. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {j r : Test ι Bool} {l : List (Test ι Bool)} {k : Bool}

def Spent (g : List ι) (p : States ι) := ∀ i ∈ g, off (p i) = true

theorem Spent.none (m : Spent g p) {x : Test ι α} : ¬sees g p x a := by
  rintro ⟨i,t,v,_⟩
  have e := m i t
  rw [v] at e
  contradiction

theorem free_site (z : ¬Spent g p) : 1 ≤ (ready g p).length := by
  obtain ⟨i,t⟩ := Classical.not_forall.mp z
  have m : i ∈ ready g p := by
    apply List.mem_filter.mpr
    grind
  exact List.length_pos_of_mem m

theorem final (u : Strong g p [j]) (h : old g p) : 1 ≤ (ready g p).length := by
  apply free_site
  intro m
  have y := forced u m.none
  have n : Same g p [j] [yesB] [full] := by
    apply identical
    intro i e
    have a := h i e
    have b := m i e
    unfold change
    cases v : p i <;> grind [reduce,update,yesB,off,full]
  have z := u.basic rfl rfl (fun k => by rw [observe,observe,y k]; rfl) n
    (alone_cons.mpr ⟨yes_b,by simp [alone]⟩)
  exact (alone_cons.mp z).1 rfl

theorem last_pair (u : Strong g p [j,r]) (n : ¬sees g p j yesB) :
    1 ≤ (ready g (change p j yesA)).length := by
  apply free_site
  intro m
  have a := forced u n
  have b := forced (u.tail yes_a) m.none
  have c : Same g p [j,r] [yesA,yesB] [full,empty] := by
    intro i e
    exact Cover.collide (j:=⟨yesB,j.drop⟩) (z:=⟨yesB,r.drop⟩) (i:=i) (s:=p i) (m i e)
  have z := u.basic rfl rfl (fun k => by simp [observe,a k,b k,meets,full,empty,yesA,yesB]) c
    (by simp [alone,yes_a,yes_b])
  exact (alone_cons.mp z).1 rfl

end Pinwheel.Collective.Flow.Counters
