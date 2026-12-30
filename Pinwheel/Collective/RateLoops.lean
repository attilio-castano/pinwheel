import Pinwheel.Collective.RateAtlas

/-! Words attaining the vertices. Each restores every individual
input, so the repetition counts can be chosen independently.
An entry and exit are paid once for a whole run at one rate. -/
namespace Pinwheel.Collective.Feedback.Rate

open Index Weight

def repeatWord (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ repeatWord w n

structure Loop where
  enter : Word
  body : Word
  leave : Word
  left : Nat
  right : Nat

namespace Loop

def price (d : Loop) (side : Bool) := if side then d.right else d.left

def word (d : Loop) (n : Nat) :=
  d.enter ++ (repeatWord d.body n ++ d.leave)

def Valid (d : Loop) (q : Nat) :=
  let v := arrive d.enter q
  arrive d.body v = v ∧ arrive d.leave v = q ∧
  ∀ side, bill side v d.body = d.price side

variable {d : Loop} {q : Nat}

theorem repeat_length (w : Word) (n : Nat) :
    (repeatWord w n).length = n*w.length := by
  induction n <;> simp_all [repeatWord, Nat.succ_mul, Nat.add_comm]

theorem size (d : Loop) (n : Nat) :
    (d.word n).length = (d.word 0).length+n*d.body.length := by
  simp [word, repeat_length, repeatWord]
  omega

theorem lap (ok : d.Valid q) (n : Nat) (side : Bool) :
    let v := arrive d.enter q
    arrive (repeatWord d.body n) v = v ∧
    bill side v (repeatWord d.body n) = n*d.price side := by
  induction n
  · simp [repeatWord, arrive, bill]
  rename_i n ih
  dsimp only [Valid] at ok
  dsimp only at ih ⊢
  rw [repeatWord, arrive_append, bill_append, ok.1, ok.2.2, ih.1, ih.2, Nat.succ_mul, Nat.add_comm]
  exact ⟨rfl, rfl⟩

theorem result (ok : d.Valid q) (n : Nat) (side : Bool) :
    arrive (d.word n) q = q ∧
    bill side q (d.word n) = bill side q (d.word 0) + n*d.price side := by
  obtain ⟨again, fee⟩ := lap ok n side
  dsimp only [Valid] at ok
  unfold word
  rw [arrive_append, arrive_append, again, ok.2.1, bill_append, bill_append, again, fee, repeatWord, List.nil_append, bill_append]
  exact ⟨rfl, by omega⟩

end Loop

def slow : Loop := ⟨[], digits 5 0x1f, [], 2, 1⟩
def fast : Loop := ⟨digits 6 0x0, digits 3 0x0, digits 17 0x180ff, 2, 1⟩
def five : Loop := ⟨digits 7 0x8, digits 24 0x888888, digits 15 0x788f, 14, 8⟩
def three : Loop := ⟨digits 13 0xc46, digits 9 0x1b6, digits 5 0x1f, 5, 3⟩

theorem vertices : (∀ q : Digit, slow.Valid q.val ∧ fast.Valid q.val ∧ five.Valid q.val) ∧
    ∀ q : Fin 3, three.Valid q.val := by
  unfold Loop.Valid
  decide +kernel

theorem costs :
    slow.body.length = 5 ∧ fast.body.length = 3 ∧ five.body.length = 24 ∧ three.body.length = 9 ∧
    (slow.word 0).length = 0 ∧ (fast.word 0).length = 23 ∧
    (five.word 0).length = 22 ∧ (three.word 0).length = 18 := by
  decide +kernel

def blend (d : Loop) (a b c : Nat) := slow.word a ++ (fast.word b ++ d.word c)

def overhead (d : Loop) := blend d 0 0 0

theorem span (d : Loop) (a b c : Nat) :
    (blend d a b c).length = 23 + (d.word 0).length + 5*a + 3*b + c*d.body.length := by
  simp only [blend, List.length_append]
  rw [slow.size a, fast.size b, d.size c, costs.1, costs.2.1, costs.2.2.2.2.1, costs.2.2.2.2.2.1]
  omega

theorem mixed {d : Loop} {q : Digit} (ok : d.Valid q.val)
    (a b c : Nat) (side : Bool) :
    run (phase q) (blend d a b c) = phase q ∧
    charge side (phase q) (blend d a b c) = charge side (phase q) (overhead d)
      + a*slow.price side + b*fast.price side + c*d.price side := by
  have lt : q.val < 36 := by omega
  obtain ⟨s, f, _⟩ := vertices.1 q
  have eq : arrive (blend d a b c) q.val = q.val := by
    simp only [blend, arrive_append, (Loop.result s a side).1, (Loop.result f b side).1, (Loop.result ok c side).1]
  refine ⟨?_,?_⟩
  · rw [← represented, ← (advance _ lt).2, eq]
  rw [← represented, ← counted lt, ← counted lt]
  simp only [overhead, blend, bill_append, (Loop.result s a side).1, (Loop.result s 0 side).1, (Loop.result f b side).1, (Loop.result f 0 side).1]
  rw [(Loop.result s a side).2, (Loop.result f b side).2, (Loop.result ok c side).2]
  omega

end Pinwheel.Collective.Feedback.Rate
