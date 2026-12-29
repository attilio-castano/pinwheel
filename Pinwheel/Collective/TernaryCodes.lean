import Pinwheel.Collective.Ternary

/-! One representative of each permitted transformation.
Only codes whose three destinations are in cyclic order are used. -/
namespace Pinwheel.Collective.Ternary

open Cycle

def table : List (BitVec 17) :=
  [80, 120, 112, 24, 56, 30044, 16, 0, 48,
   504, 248, 0, 8, 40, 12, 0, 252, 4,
   496, 128380, 240, 0, 60, 28, 340, 124, 20]

def code (a b c : Digit) : List Bool :=
  let word := table[9*a.val + 3*b.val + c.val]?.getD 0
  (List.range 17).map fun i => word.getLsbD (16-i)

@[simp] theorem length (a b c : Digit) : (code a b c).length = 17 := by
  simp [code]

theorem realizes : ∀ a b c, allowed a b c → run origin (code a b c) = target a b c := by
  decide +kernel

theorem optimal : Complete 17 :=
  fun a b c h => ⟨_, length a b c, realizes a b c h⟩

def wide (a b c : Digit) := false :: code b c a

theorem padded {a b c : Digit} (h : allowed a b c) :
    run origin (wide a b c) = target a b c := by
  have perm : allowed b c a := by unfold allowed at h ⊢; omega
  rw [wide, rotate, realizes b c a perm]
  rfl

theorem optimalWide : Leading 18 :=
  fun a b c h => ⟨code b c a, congrArg (· + 1) (length _ _ _), padded h⟩

structure Op where
  a : Digit
  b : Digit
  c : Digit
  ok : allowed a b c

def Op.word (f : Op) (lead : Bool) :=
  if lead then wide f.a f.b f.c else code f.a f.b f.c

def Op.next (f : Op) (x : Digit) : Digit :=
  if x.val = 0 then f.a else if x.val = 1 then f.b else f.c

theorem Op.action (f : Op) (lead : Bool) (x : Digit) :
    act 9 (waveform 3 (f.word lead)) (4*x.val) = 4*(f.next x).val := by
  have h : run origin (f.word lead) = target f.a f.b f.c :=
    match lead with
    | false => realizes _ _ _ f.ok
    | true => padded f.ok
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) x with rfl | rfl | rfl
  · exact congrArg Prod.fst h
  · exact congrArg (fun y => y.2.1) h
  exact congrArg (fun y => y.2.2) h

def schedule (lead : Bool) (ops : List Op) := ops.flatMap (Op.word · lead)

def advance (x : Digit) (ops : List Op) := ops.foldl (fun q f => f.next q) x

theorem execute (lead : Bool) (ops : List Op) (x : Digit) :
    act 9 (waveform 3 (schedule lead ops)) (4*x.val) = 4*(advance x ops).val := by
  induction ops generalizing x
  · rfl
  rename_i f ops ih
  change act 9 (waveform 3 (f.word lead ++ schedule lead ops)) (4*x.val) = 4*(advance (f.next x) ops).val
  rw [waveform, List.flatMap_append, Cycle.append, ← waveform, ← waveform, Op.action, ih]

def width (lead : Bool) := 17 + lead.toNat

theorem size (lead : Bool) (ops : List Op) :
    (schedule lead ops).length = ops.length * width lead := by
  induction ops
  · simp [schedule]
  rename_i f ops ih
  change (f.word lead ++ schedule lead ops).length = _
  rw [List.length_append, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
  cases lead <;> simp [Op.word, wide, width]

/-- The engine presents the release flag two clocks after the raw
input used to make this decision. The two readers observe it at
offsets 3 and 7, plus an optional common offset. -/
def tap (q : Nat) (w : List Bool) (j : Nat) :=
  let r := act 9 (w.take j) q
  decide (1 ≤ r ∧ r ≤ 3)

def read (q : Nat) (w : List Bool) (offset : Nat) :=
  (tap q w (1+offset)).toNat + 2*(tap q w (5+offset)).toNat

theorem window : ∀ (x : Digit) (b c : Bool) (d : Fin 3), (b = false ∨ d = 0) →
    read (4*x.val) (waveform 3 [b,c]) d.val = x.val := by
  decide +kernel

def remainder (lead : Bool) (ops : List Op) :=
  schedule lead ops ++ (if lead then [false] else []) ++ [true, true]

private theorem pair (lead : Bool) (ops : List Op) :
    ∃ b c rest, remainder lead ops = [b,c] ++ rest ∧ (b = false ∨ lead = false) := by
  have h : 2 ≤ (remainder lead ops).length := by simp [remainder]; omega
  have front : lead = true → ∃ t, remainder lead ops = false :: t := by
    rintro rfl
    cases ops <;> simp [remainder, schedule, Op.word, wide]
  generalize remainder lead ops = w at *
  match w with
  | [] | [_] => simp at h
  | b :: c :: t =>
    refine ⟨b, c, t, rfl, ?_⟩
    cases lead <;> simp_all

theorem observe {lead : Bool} (before after : List Op) (x : Digit) (d : Fin 3)
    (safe : lead = true ∨ d = 0) :
    read (act 9 (waveform 3 (schedule lead before)) (4*x.val))
      (waveform 3 (remainder lead after)) d.val = (advance x before).val := by
  obtain ⟨b, c, w, eq, zero⟩ := pair lead after
  have ok : b = false ∨ d = 0 := by grind
  rw [execute, eq, waveform, List.flatMap_append, ← waveform, ← waveform]
  have len : (waveform 3 [b,c]).length = 8 := by simp [waveform, symbol]
  have hz := window (advance x before) b c d ok
  unfold read tap at hz ⊢
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega), hz]

theorem one_late : read 0 (waveform 3 [true, true]) 1 = 2 := by
  decide

end Pinwheel.Collective.Ternary
