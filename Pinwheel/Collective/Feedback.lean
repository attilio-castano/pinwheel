import Pinwheel.Collective.GuardClock

/-! A pair of guarded streams with feedback. Both tests see the
same raw X. C wants X=V=0. E wants X=0 and U=1. Neither guard
has a TX or RX operand. The delayed outputs U and V are part of
the state, since a decision uses inputs from two clocks ago. -/
namespace Pinwheel.Collective.Feedback

open Cycle

def c : Profile := ⟨2, 0, 3, 0⟩
def e : Profile := ⟨0, 7, 3, 2⟩

structure Joint where
  qc : Nat
  qe : Nat
  u : Bool
  v : Bool
  nextU : Bool
  nextV : Bool
  deriving DecidableEq, Repr

def step (s : Joint) (x : Bool) : Joint :=
  ⟨tick 6 s.qc (!x && !s.v), tick 11 s.qe (!x && s.u),
   s.nextU, s.nextV, c.releases s.qc, e.releases s.qe⟩

def slot (s : Joint) (b : Bool) := step (step (step (step s b) b) b) false

def run (s : Joint) (w : List Bool) := w.foldl slot s

def taps (s : Joint) : List Bool → List Bool
  | [] => []
  | b :: bs => s.u :: taps (slot s b) bs

theorem append (s : Joint) (xs ys : List Bool) :
    run s (xs ++ ys) = run (run s xs) ys := List.foldl_append

abbrev Digit := Fin 5

def phase (q : Digit) : Joint :=
  match q.val with
  | 0 => ⟨1, 10, true, false, true, false⟩
  | 1 => ⟨5, 6, false, false, false, false⟩
  | 2 => ⟨1, 2, true, false, true, false⟩
  | 3 => ⟨0, 0, false, false, false, false⟩
  | _ => ⟨5, 0, false, false, false, false⟩

def first : Joint := ⟨2, 0, true, true, true, true⟩

def header := [true, false, true, false] -- after the first 1
def signature (q : Digit) :=
  match q.val with
  | 0 => [false, true, false, false]
  | 1 => [true, false, false, true]
  | 2 => [false, false, true, false]
  | 3 => [false, true, false, true]
  | _ => [true, false, true, false]

def rotate (q : Digit) : Digit := q + 1

def digits (n value : Nat) :=
  (List.range n).map fun i => value.testBit (n-1-i)

def quiet := digits 32 0x000180ff

def mask (xs ys : List Bool) := xs.zipWith (· && ·) ys

@[simp] theorem digits_length (n x : Nat) : (digits n x).length = n := by
  simp [digits]

theorem taps_append (s : Joint) (xs ys : List Bool) :
    taps s (xs ++ ys) = taps s xs ++ taps (run s xs) ys := by
  induction xs generalizing s
  · rfl
  rename_i b bs ih
  exact congrArg (s.u :: ·) (ih (slot s b))

@[simp] theorem taps_length (s : Joint) (w : List Bool) : (taps s w).length = w.length := by
  induction w generalizing s
  · rfl
  rename_i b bs ih
  simp [taps, ih]

theorem launched : run first header = phase 0 := by
  decide +kernel

theorem rotation : ∀ q, slot (phase q) true = phase (rotate q) := by
  decide +kernel

theorem distinct : ∀ a b, signature a = signature b → a = b := by
  decide +kernel

theorem postlude : ∀ q,
    run (phase (rotate q)) (on 4) = phase q ∧ taps (phase (rotate q)) (on 4) = signature q := by
  decide +kernel

theorem bypass : ∀ q, run (phase q) quiet = phase q ∧
    (taps (phase q) quiet).drop 28 = signature q := by
  decide +kernel

theorem pass (w : List Bool) : mask w (on w.length) = w := by
  induction w
  · rfl
  rename_i b w ih
  simp [mask, on, List.replicate_succ] at ih ⊢
  exact ih

abbrev Op := Digit → Digit

def Encodes (f : Op) (w : List Bool) : Prop :=
  w.length = 32 ∧ mask w quiet = quiet ∧
    ∀ q, run (phase q) w = phase (f q) ∧ (taps (phase q) w).drop 28 = signature (f q)

def transmit (z : Nat) := digits 28 z ++ on 4

theorem encodes {f : Op} {z : Nat} (fixed : mask (transmit z) quiet = quiet)
    (reaches : ∀ q, run (phase q) (digits 28 z) = phase (rotate (f q))) :
    Encodes f (transmit z) := by
  refine ⟨by simp [transmit, on], fixed, fun q => ?_⟩
  rw [transmit, append, taps_append, reaches]
  simpa using And.intro (postlude (f q)).1
    ((List.drop_left (l₁ := taps (phase q) (digits 28 z))).trans (postlude (f q)).2)

structure Library where
  code : Op → List Bool
  spec : ∀ f, Encodes f (code f)

def select (b : Bool) := if b then on 32 else quiet

@[simp] theorem length_select (b : Bool) : (select b).length = 32 := by
  cases b <;> simp [select, on, quiet]

abbrev Request := Op × Bool

def update (q : Digit) (r : Request) := if r.2 then r.1 q else q

namespace Library

variable (book : Library)

def block (r : Request) := mask (book.code r.1) (select r.2)

@[simp] theorem length (f : Op) : (book.code f).length = 32 := (book.spec f).1

@[simp] theorem length_block (r : Request) : (book.block r).length = 32 := by
  simp [block, mask]

theorem apply (q : Digit) (r : Request) :
    run (phase q) (book.block r) = phase (update q r) ∧
      (taps (phase q) (book.block r)).drop 28 = signature (update q r) := by
  obtain ⟨f, b⟩ := r
  cases b
  · simpa [block, update, select, (book.spec f).2.1] using bypass q
  have eq : mask (book.code f) (on 32) = book.code f := by simpa using pass (book.code f)
  simpa [block, select, update, eq] using (book.spec f).2.2 q

def offer (fs : List Op) := header ++ fs.flatMap book.code
def choose (bs : List Bool) := header ++ bs.flatMap select

theorem combine (rs : List Request) :
    mask (book.offer (rs.map Prod.fst)) (choose (rs.map Prod.snd)) =
      header ++ rs.flatMap book.block := by
  rw [offer, choose, mask, List.zipWith_append rfl]
  congr 1
  induction rs
  · rfl
  rename_i r rs ih
  simp only [List.map_cons, List.flatMap_cons]
  rw [List.zipWith_append (by simp), ih]
  rfl

theorem span (rs : List Request) :
    (rs.flatMap book.block).length = 32*rs.length := by
  induction rs
  · rfl
  rename_i r rs ih
  simp [ih, Nat.mul_add, Nat.add_comm]

theorem sequence (rs : List Request) (q : Digit) :
    run (phase q) (rs.flatMap book.block) = phase (rs.foldl update q) := by
  induction rs generalizing q
  · rfl
  rename_i r rs ih
  rw [List.flatMap_cons, append, (book.apply q r).1, ih, List.foldl_cons]

def reply (rx : List Bool) (i : Nat) := (rx.drop (4 + 32*i + 28)).take 4

theorem read (before after : List Request) (r : Request) :
    let rs := before ++ r :: after
    let x := mask (book.offer (rs.map Prod.fst)) (choose (rs.map Prod.snd))
    reply (taps first x) before.length =
      signature (update (before.foldl update 0) r) := by
  dsimp only
  rw [book.combine, List.flatMap_append, List.flatMap_cons, taps_append, launched,
    taps_append, book.sequence, taps_append]
  unfold reply
  rw [← List.drop_drop, ← List.drop_drop (j := 4),
    List.drop_left' (by rfl), List.drop_left' (by simp only [taps_length, span])]
  rw [List.drop_append_of_le_length (by simp), List.take_left' (by simp), (book.apply _ _).2]

end Library

end Pinwheel.Collective.Feedback
