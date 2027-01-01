import Pinwheel.Collective.AnchorChange

/-! Only two sender roles per priority. No restriction on the dates of earlier eliminations. -/
namespace Pinwheel.Collective.Anchor

open Inhibit Alphabet
open Radix (Live value)

variable {ι : Type} {g h : Group ι} {s r : States ι} {a b : ι}
  {u : Command ι} {xs : List (Command ι)} {k n : Nat}
  {v : Nat} {f : Fin (2^v) → ι}

def trial (xs : List (Command ι)) (g : Group ι) (a : ι) (f : Fin (2^v) → ι) (j : Fin (2^v)) :=
  seen (f j :: a :: g) Inhibit.initial xs

/-- Add a single new highest priority and then one more row at that
priority. Across the second group of tests, only the additional row varies. -/
structure Test (xs : List (Command ι)) (g : Group ι) (a : ι) (f : Fin (2^v) → ι) : Prop where
  first : Stays (a::g) a Inhibit.initial xs
  removes : ∀ b ∈ g, ¬ Stays (a::g) b Inhibit.initial xs
  ties : ∀ j, Stays (f j :: a :: g) a Inhibit.initial xs
  distinct : Function.Injective (trial xs g a f)

def Survives (g : Group ι) (xs : List (Command ι)) :=
  ∃ a ∈ g, Stays g a Inhibit.initial xs

theorem Test.pick (ok : Test xs g a f) (past : Survives g xs) :
    ∃ j, goal (2^v) (seen g Inhibit.initial xs) ≤ trial xs g a f j + 1 := by
  obtain ⟨b,hb,s⟩ := past
  rcases change (r:=Inhibit.initial) (fun _ _ => rfl) hb s a with same|⟨lt,k,_,zero,on⟩
  · exact False.elim (ok.removes b hb same.2)
  apply reach ok.distinct _ zero
  · intro j
    exact on _ (by simp) _ (ok.ties j)
  · intro j
    exact Nat.lt_of_lt_of_le lt (mono (a:=a) (by simp) ok.first (f j))

theorem Test.has (ok : Test xs g a f) (j : Fin (2^v)) : Survives (f j :: a :: g) xs := by
  exact ⟨a,by simp,ok.ties j⟩

theorem carry {x y : Nat} (b : Nat) (e : x ≤ y+1) :
    up x (2^b) + 2^b ≤ goal (2^b) y := by
  have p := Nat.two_pow_pos b
  apply Nat.add_le_add_right
  exact least p (Nat.le_trans e (above _ p)) (Nat.dvd_mul_left _ _)

end Pinwheel.Collective.Anchor
