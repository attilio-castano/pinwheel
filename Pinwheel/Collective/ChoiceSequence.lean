import Pinwheel.Collective.ChoiceAlphabet

/-! A list of questions with private answers. The sender for each
participant sees only that participant's answers. The resulting
commands accumulate two signed totals along the actual path. -/
namespace Pinwheel.Collective.Feedback.Choice

open Rate (Word)
open Weight

structure Question (α : Type) where
  low : Word
  high : Word
  ordered : Below low high
  answer : α → Bool

variable {α : Type} {n c e : Nat}

namespace Question

def pick (a : Question α) (b : Bool) := if b then a.high else a.low

def joint (one : α) (others : List α) (a : Question α) :=
  a.answer one && others.all a.answer

def emit (qs : List (Question α)) (select : Question α → Bool) :=
  qs.flatMap fun a => a.pick (select a)

def send (qs : List (Question α)) (i : α) := emit qs fun a => a.answer i

def combine (one : α) (others : List α) (tx : α → Word) :=
  others.foldr (fun i t => mask (tx i) t) (tx one)

variable (a : Question α) (qs : List (Question α))

@[simp] theorem span (b : Bool) : (a.pick b).length = a.low.length := by
  cases b <;> simp [pick, a.ordered.1]

theorem meet (b d : Bool) : mask (a.pick b) (a.pick d) = a.pick (b && d) := by
  have swap : mask a.low a.high = mask a.high a.low := by
    unfold mask
    rw [List.zipWith_comm]
    simp only [Bool.and_comm]
  cases b <;> cases d
  · exact (Below.same _).2
  · exact swap.trans a.ordered.2
  · exact a.ordered.2
  exact (Below.same _).2

theorem jointly (f g : Question α → Bool) :
    mask (emit qs f) (emit qs g) = emit qs (fun q => f q && g q) := by
  induction qs
  · rfl
  rename_i a qs ih
  unfold emit mask at *
  simp only [List.flatMap_cons]
  rw [List.zipWith_append (by simp), ih,
    show List.zipWith (· && ·) (a.pick (f a)) (a.pick (g a)) = _ from a.meet _ _]

theorem unanimous (one : α) (others : List α) :
    combine one others (send qs) = emit qs (joint one others) := by
  induction others
  · simp [combine, send, show joint one [] = fun a => a.answer one by funext a; simp [joint]]
  rename_i i others ih
  unfold combine at *
  rw [List.foldr_cons, ih, send, jointly]
  congr 1
  funext a
  simp [joint, Bool.and_left_comm]

end Question

structure Command (α : Type) (n c e : Nat) where
  op : OpCode
  test : Question α
  valid : Exact op n c e test.low test.high

namespace Command
open Question

def action (d : Command α n c e) (b : Bool) :=
  if b then d.op.high else d.op.low

def fee (d : Command α n c e) (b : Bool) :=
  if b then d.op.right else d.op.left

variable (one : α) (others : List α) (ds : List (Command α n c e))

def tx := send (ds.map Command.test)
def line := combine one others (tx ds)

def finish : List (Command α n c e) → Op
  | [] => id
  | d :: rest => finish rest ∘ d.action (joint one others d.test)

def bill : List (Command α n c e) → Fee
  | [] => 0
  | d :: rest =>
    let b := joint one others d.test
    d.fee b + (bill rest).via (d.action b)

theorem sound (d : Command α n c e) (b : Bool) :
    Pays (d.test.pick b) (d.action b) (d.fee b) (money c e) := by
  cases b
  · exact d.valid.2.2.1
  exact d.valid.2.2.2

@[simp] theorem length (i : α) : (tx ds i).length = n*ds.length := by
  induction ds
  · rfl
  rename_i d ds ih
  change (d.test.pick (d.test.answer i) ++ tx ds i).length = _
  rw [List.length_append, span, d.valid.1, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

@[simp] theorem empty : line (n := n) (c := c) (e := e) one others [] = [] := by
  rw [line, tx, unanimous]
  rfl

theorem step (d : Command α n c e) :
    line one others (d::ds) = d.test.pick (joint one others d.test) ++ line one others ds := by
  rw [line, tx, unanimous, line, tx, unanimous]
  rfl

@[simp] theorem duration : (line one others ds).length = n*ds.length := by
  induction ds
  · simp
  rename_i d ds ih
  rw [step, List.length_append, span, d.valid.1, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem execute : Pays (line one others ds) (finish one others ds) (bill one others ds)
    (fun s => (ds.length : Int) * money c e s) := by
  induction ds
  · rw [empty]
    exact fun q => ⟨rfl,fun s => by simp [bill, charge]⟩
  rename_i d ds ih
  rw [step]
  have cost : (fun s => (((d :: ds).length : Nat) : Int) * money c e s) =
      (fun s => money c e s + (ds.length : Int)*money c e s) := by
    funext s
    simp [Int.add_mul, Int.add_comm]
  rw [cost]
  exact (sound d _).seq ih

theorem compile {o : OpCode} (s : HasCode o n c e) (answer : α → Bool) :
    ∃ d : Command α n c e, d.op = o ∧ d.test.answer = answer := by
  obtain ⟨l,h,hc⟩ := s
  exact ⟨⟨o, ⟨l,h,hc.2.1,answer⟩,hc⟩,rfl,rfl⟩

theorem seq (us : List (Command α n c e)) :
    line one others (ds++us) = line one others ds ++ line one others us ∧
    finish one others (ds++us) = finish one others us ∘ finish one others ds ∧
    bill one others (ds++us) =
      bill one others ds + (bill one others us).via (finish one others ds) := by
  induction ds
  · exact ⟨by simp, rfl, Fee.ext fun _ _ => by simp [bill, finish]⟩
  rename_i d ds ih
  rw [List.cons_append, step, step, ih.1, List.append_assoc, finish, finish, ih.2.1]
  refine ⟨rfl,rfl,?_⟩
  ext s q
  simp [bill, ih.2.2, Int.add_assoc]

end Command

open Cycle

theorem probe : ∀ q : Digit, run (phase q) (on 5) = phase q ∧
    (taps (phase q) (on 5)).drop 1 = signature q ∧
    charge false (phase q) (on 5) = 2 ∧ charge true (phase q) (on 5) = 1 := by
  decide +kernel

theorem Question.frame (qs : List (Question α)) (one : α) (others : List α)
    (before after : Word) :
    combine one others (fun i => before ++ send qs i ++ after) =
      before ++ combine one others (send qs) ++ after := by
  induction others
  · rfl
  rename_i i others ih
  unfold combine at *
  rw [List.foldr_cons, ih, List.foldr_cons]
  have equal : (send qs i).length = (others.foldr (fun index t => mask (send qs index) t)
      (send qs one)).length := by
    change _ = (combine one others (send qs)).length
    simp [unanimous,send,emit]
  have append_mask (u v r z : Word) (equal : u.length = v.length) :
      mask (u++r) (v++z) = mask u v ++ mask r z := List.zipWith_append equal
  rw [append_mask _ _ _ _ (by simp [equal]), append_mask _ _ _ _ rfl,
    (Below.same before).2, (Below.same after).2]

namespace Command

variable (one : α) (others : List α) (ds : List (Command α n c e))

/-- Exclude the first symbol, which starts the wait. -/
def packet (i : α) := header ++ tx ds i ++ on 5

def wire := Question.combine one others (packet ds)

/-- The header costs two on each guard. The final read costs two
on C and one on E. -/
def expected (s : Bool) :=
  (if s then 3 else 4) + (ds.length : Int) * money c e s + bill one others ds s 0

@[simp] theorem packet_length (i : α) : (packet ds i).length = 9 + n*ds.length := by
  simp [packet,header,on]
  omega

theorem resolve : wire one others ds = header ++ line one others ds ++ on 5 := by
  exact Question.frame _ _ _ _ _

theorem symbols : (wire one others ds).length = 9 + n*ds.length := by
  simp [resolve, header, on]
  omega

theorem charges (s : Bool) :
    (charge s first (wire one others ds) : Int) = expected one others ds s := by
  obtain ⟨out,pay⟩ := execute one others ds 0
  rw [resolve, charge_append, charge_append, Feedback.append, launched, out,
    Int.natCast_add, Int.natCast_add, pay]
  have prefixFee : charge s first header = 2 := by cases s <;> rfl
  rw [prefixFee, expected]
  have test := (probe (finish one others ds 0)).2.2
  cases s <;> simp only [test.1, test.2, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem reads :
    run first (wire one others ds) = phase (finish one others ds 0) ∧
    (taps first (wire one others ds)).drop (5+n*ds.length) = signature (finish one others ds 0) := by
  rw [resolve, Feedback.append, taps_append, Feedback.append, launched, (execute one others ds 0).1]
  have answer := probe (finish one others ds 0)
  refine ⟨answer.1, ?_⟩
  rw [show 5+n*ds.length = (4+n*ds.length)+1 by omega, ← List.drop_drop,
    List.drop_left' (by simp [header]; omega)]
  exact answer.2.1

end Command

end Pinwheel.Collective.Feedback.Choice
