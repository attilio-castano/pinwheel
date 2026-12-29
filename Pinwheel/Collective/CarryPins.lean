import Pinwheel.Collective.CarryEngine

/-! Reading the arithmetic result from the output enables of the
actual helper. No program, host input or externally reset phase
is supplied at internal symbol boundaries. -/
namespace Pinwheel.Collective.Carry

open Program.StreamingReady Pipeline

def cut (ab : Pair) (q : Nat) := scan q ((frame ab).take 25)

def Slice (ab : Pair) (q : Nat) : Prop :=
  (frame ab).length = 35 ∧ (cut ab q).count < 4 ∧
  (scan q (frame ab)).response[22]?.getD false = released (cut ab q).phase
deriving Decidable

def drive (b : Bool) : Pins := if b then {} else held

def observe (h : Circuit a) (t : Nat) : Nat → List Pins
  | 0 => []
  | n+1 => (h.state (t+27)).pins :: observe h (t+35) n

variable {a t q n : Nat} {h : Circuit a} {c : Bool}

theorem slice (ab : Pair) (w : Represents q c) : Slice ab q := by
  obtain ⟨a,b⟩ := ab
  rcases w with rfl | ⟨rfl, rfl⟩
  · decide +revert +kernel
  · decide +revert +kernel

/-- Among these 33 interior sample positions on the common clock,
one works for every input and both incoming phases. -/
theorem unique (j : Fin 33) :
    (∀ a b c : Bool, released (scan (phase c) ((frame (a,b)).take j.val)).phase =
      (a ^^ b ^^ c)) ↔ j.val = 25 := by
  decide +revert +kernel

theorem tap {ab : Pair} (w : Represents q c) (seen : Sees h t (frame ab))
    (live : Live (h.state (t+2)) q (n+4)) :
    (h.state (t+27)).pins = drive ((scan q (frame ab)).response[22]?.getD false) := by
  obtain ⟨len, left, output⟩ := slice ab w
  rw [← List.take_append_drop 25 (frame ab)] at seen
  have front := seen.append.1
  have len' : ((frame ab).take 25).length = 25 := by simp [len]
  have state := advance (q := q) (n := n + 4 - (cut ab q).count) front (by omega)
    (by change Live _ _ ((cut ab q).count + _); rw [Nat.add_sub_of_le (by omega)]; exact live)
  rw [len', show t + 25 + 2 = t + 27 by omega] at state
  rw [output]
  exact state.2.2.2.2.2.2

theorem outputs (xs : List Pair) (w : Represents q c)
    (seen : Sees h t (xs.flatMap frame))
    (live : Live (h.state (t+2)) q (4*xs.length)) :
    observe h t xs.length =
      (read xs.length (scan q (xs.flatMap frame)).response).map drive := by
  induction xs generalizing t q c
  · rfl
  rename_i ab xs ih
  obtain ⟨space, _, _⟩ := slice ab w
  obtain ⟨len, state, count, _⟩ := column ab q c w
  rw [List.flatMap_cons] at seen
  obtain ⟨front, tail⟩ := seen.append
  rw [space] at tail
  rw [List.length_cons, Nat.mul_succ] at live
  simp only [List.length_cons, List.flatMap_cons, scan_append, observe, read, List.map_cons]
  rw [List.getElem?_append_left (by omega), ← len, List.drop_left, len, tap w front live]
  congr 1
  by_cases empty : xs.length = 0
  · rw [empty]; rfl
  apply ih (.inl state) tail
  rw [← space]
  apply advance front (by omega)
  rw [count, Nat.add_comm 4]
  exact live

/-- With the independently encoded inputs wired to C and its first
guard armed, sampling output 0 with a pull-up returns the full sum.
The other drivers on this output must be released at the taps. -/
theorem pinSum (xs : List Pair)
    (seen : Sees h t ((xs ++ [(false,false)]).flatMap frame))
    (live : Live (h.state (t+2)) 0 (4*(xs.length+1))) :
    ∃ result, observe h t (xs.length+1) = result.map drive ∧
      number result = number (xs.map Prod.fst) + number (xs.map Prod.snd) := by
  refine ⟨_, ?_, full xs⟩
  have proof := outputs (xs ++ [(false,false)]) (q := 0) (c := false) (.inr ⟨rfl,rfl⟩)
    seen (by simpa using live)
  simpa using proof

end Pinwheel.Collective.Carry
