import Pinwheel.Collective.FlowPolicyTree

/-! A postfix list carries the policy between compilers. Nat tags zero
and one combine two subtrees. All others specify a block of tag minus one. -/
namespace Pinwheel.Collective.Flow.Choice.Tree

open Screen (Mask)

def tokens : Tree → List Nat
  | .block n => [n+2]
  | .both a b => a.tokens ++ b.tokens ++ [0]
  | .prefer a b => a.tokens ++ b.tokens ++ [1]

def read (st : List Tree) : List Nat → Option (List Tree)
  | [] => some st
  | 0::l => match st with
    | b::a::tail => read (.both a b :: tail) l
    | _ => none
  | 1::l => match st with
    | b::a::tail => read (.prefer a b :: tail) l
    | _ => none
  | (n+2)::l => read (.block n :: st) l

theorem decode (p : Tree) (s : List Tree) (l : List Nat) :
    read s (p.tokens ++ l) = read (p::s) l := by
  induction p generalizing s l
  · rfl
  all_goals rename_i p q a b
  all_goals rw [tokens,List.append_assoc,List.append_assoc,a,b]; rfl

theorem roundTrip (p : Tree) : read [] p.tokens = some [p] := by
  simpa [read] using decode p [] []

end Pinwheel.Collective.Flow.Choice.Tree
