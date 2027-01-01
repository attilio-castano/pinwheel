import Pinwheel.Collective.ListenBasis

/-! One shared code supports any subset using only parity of the relay. No change of output polarity between rounds. -/
namespace Pinwheel.Collective.Listen

open Assignment (level score Pulse filtered)
open Standings (Field)

variable {ι : Type} {g : List ι} {i j v : ι} {h a : Field ι}
  {xs ys : List (Field ι)} {bs cs ms : List Bool} {d k n m : Nat} {b : Bool}

def toggle (a : Field ι) : Bool → List ι → List Bool
  | _,[] => []
  | z,i::g => (z ^^ a i) :: toggle a (a i) g

variable {z : Bool}

theorem toggleLength : (toggle a z g).length = g.length := by
  induction g generalizing z <;> simp [toggle, *]

theorem flip : Standings.odd (b.toNat + n) = (b ^^ Standings.odd n) := by
  rw [Nat.add_comm,Bool.xor_comm]
  cases b
  · exact Standings.oddStep (n:=n) false
  · exact Standings.oddStep (n:=n) true

theorem parityBit [DecidableEq ι] (m : i ∈ g) :
    Standings.odd (hits (basis g) (List.replicate g.length true) (toggle a z g) i) = (z ^^ a i) := by
  induction g generalizing z
  · simp at m
  rename_i j g ih
  rw [basis,List.map_cons,List.length_cons,List.replicate_succ,toggle,hitStep,flip]
  by_cases e : i = j
  · subst i
    simp [spot,Standings.odd]
  · have l := (List.mem_cons.mp m).resolve_left e
    rw [←basis,spot,decide_eq_false e,Bool.false_and,if_neg (by decide),ih l]
    cases z <;> cases a j <;> cases a i <;> rfl

theorem arbitraryParity [DecidableEq ι] : Arbitrary g (basis g) := by
  intro f
  refine ⟨List.replicate g.length true,toggle f false g,?_,?_,Standings.odd,?_⟩
  · simp [basis]
  · simp [basis,toggleLength]
  · intro i m
    rw [parityBit m,Bool.false_xor]

end Pinwheel.Collective.Listen
