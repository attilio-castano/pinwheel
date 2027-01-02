import Pinwheel.Collective.TimedCut
import Pinwheel.Collective.TimedContract

/-! Nested assignments recover all dates. Even an arbitrary
readout must respect their order for a monotone task. -/
namespace Pinwheel.Collective.Timed

open Classical Skew
variable {a b c : Plan} {word : Line} {g h : Group} {v : Veto}
variable {s t u j i r k l d m q : Nat}
variable {lo base mid hi n w : Nat} {P Q : Prop}
variable {finish date : Nat → Nat} {f : Line → Nat} {target : Line → Nat}

def Implements (a : Plan) (f : Line → Nat) :=
  ∀ word, Runs word a 0 (f word)

def Monotone (target : Line → Nat) := ∀ x y, Covers x y → target x ≤ target y

theorem sectionOf (compute : Implements a f) (ok : Ends a.sends finish)
    (word : Line) : f (initial finish (f word)) = f word := by
  let j := f word
  have trimmed := (compute word).trimmed ok (Nat.le_refl _)
  have clear : free (initial finish j) a.sends j := by
    intro v mem on
    exact .inr (by rw [ok _ mem]; exact on)
  have stop := fixed (a := a) clear
  exact Nat.le_antisymm ((compute _).mono stop (Nat.zero_le _))
    (trimmed.grow (compute _) (fun _ on => on.2) (Nat.le_refl _))

theorem order (compute : Implements a f) (ok : Ends a.sends finish)
    (decode : ∀ x, date (f x) = target x) (monotone : Monotone target)
    {x y : Line} (le : f x ≤ f y) : target x ≤ target y := by
  have same (word : Line) : target (initial finish (f word)) = target word := by
    rw [← decode,sectionOf compute ok,decode]
  rw [← same x,← same y]
  exact monotone _ _ fun _ le' => Nat.le_trans le' le

theorem below (compute : Implements a f) (ok : Ends a.sends finish) (n : Nat) :
    f (initial finish n) ≤ n := by
  have clear : free (initial finish n) a.sends n := by
    intro v mem on
    exact .inr (by rw [ok _ mem]; exact on)
  exact (compute _).mono (fixed clear) (Nat.zero_le _)

theorem floor (compute : Implements a f) (ok : Ends a.sends finish) (word : Line) (n : Nat) :
    f word ≤ f (initial finish n) ↔ f word ≤ n := by
  refine ⟨fun le => Nat.le_trans le (below compute ok n),?_⟩
  intro le
  rw [← sectionOf compute ok word]
  exact (compute _).grow (compute _) (fun _ on => Nat.le_trans on le) (Nat.zero_le _)

end Pinwheel.Collective.Timed
