import Pinwheel.Collective.FiveFloor

/-! Three comparisons tie the singleton prices to empty. Three tie
the pair prices to full. A seventh comparison keeps the possible premium. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {p : Machine} {g : Test} {w : List Test} {i : Slot}
variable {s : Bool} {v : List Bool} {j k c d : Nat}

theorem lowLevel (g : Test) (i : Option Slot) :
    (level g false none && level g false i) = level g false i := by
  cases g <;> rfl

theorem highLevel (g : Test) (i : Option Slot) :
    (level g true i && level g true none) = level g true none := by
  cases g
  · rfl
  rename_i f
  cases i
  · exact Bool.and_self _
  rename_i i
  rcases three i with rfl | rfl | rfl <;> simp [trio,level] <;> grind

theorem endsLevel (g : Test) :
    (level g false none && level g true none) = level g true none := by
  cases g <;> rfl

theorem ordered {s t : Bool} {a b : Option Slot}
    (levels : ∀ g, (level g t b && level g s a) = level g s a) (w : List Test) :
    Below (trace w s a) (trace w t b) := by
  induction w
  · exact Below.same _
  rename_i g w ih
  exact Below.seq (u := [level g s a]) (v := [level g t b])
    ⟨rfl,by simp [mask,levels g]⟩ ih

theorem Path.turn (h : Path p j (s::v) c) :
    c = p.bill j s + (c-p.bill j s) ∧ Path p (p.next j s) v (c-p.bill j s) := by
  cases h
  rename_i d pos le tail
  rw [Nat.add_sub_cancel_left]
  exact ⟨rfl,tail⟩

def live (p : Machine) (j k : Nat) (s t : Bool) :=
  p.next j s ≠ 0 ∧ p.next k t ≠ 0 ∧ p.bound (p.next j s) (p.next k t) ≠ 0

def tight (p : Machine) (j k : Nat) (s t : Bool) :=
  live p j k s t ∧ exactStep p j k s t

theorem stepLive {u : List Bool} {t : Bool} (ok : Sound p)
    (left : Path p j (s::v) c) (right : Path p k (t::u) d) (o : Below (s::v) (t::u)) :
    live p j k s t := by
  have h := left.turn.2
  have g := right.turn.2
  exact ⟨Nat.ne_of_gt h.pos,Nat.ne_of_gt g.pos,(lower ok h g o.tails.2).1⟩

theorem tied {u : List Bool} {t : Bool} (ok : Sound p)
    (left : Path p j (s::v) c) (right : Path p k (t::u) d) (o : Below (s::v) (t::u))
    (eq : d+p.bound j k = c+4) :
    tight p j k s t ∧ d-p.bill k t+p.bound (p.next j s) (p.next k t) = c-p.bill j s+4 := by
  obtain ⟨a,l⟩ := left.turn
  obtain ⟨b,r⟩ := right.turn
  have pair := equality ok (a ▸ left : Path p j (s::v) (p.bill j s+(c-p.bill j s)))
    (b ▸ right : Path p k (t::u) (p.bill k t+(d-p.bill k t))) l r o (by omega)
  exact ⟨⟨stepLive ok left right o,pair.1⟩,pair.2⟩

end Pinwheel.Collective.Five
