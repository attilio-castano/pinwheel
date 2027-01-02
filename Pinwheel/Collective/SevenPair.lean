import Pinwheel.Collective.SevenDrain

/-! Check both reports against one execution across a real RELEASE at the
Ready.step boundary. The listener is last and the faulty slot is omitted.
An answer records a Boolean and the first tick of the retained phase. -/
namespace Pinwheel.Collective.Seven.Forward

open Program.StreamingReady
open Machine (Circuit Free Ready)

def order (q : Trial) : List Seat :=
  ((List.finRange 7).filter fun i => i != q.fault).map some ++ [none]

def read (ph : Phase) : Option Phase := if ph.busy then none else some ph

abbrev Window := BitVec 2 × BitVec 2
abbrev Answers := List (Bool × Nat)

def view (t : Nat) (r : Bool × Nat) := if t < r.2 then none else some (status r.1)

def Report (f : Plan) (q : Trial) (s : Seat → State 1) (w : Nat → Bool)
    (pair : Window) (answers : Answers) :=
  let c := circuit f q w
  (∀ i, (c.raw s 9 i,c.raw s 20 i) = pair) ∧
  (∀ t, 1 ≤ t → (order q).map (fun i => read (c.run s t i).phase) = answers.map (view t)) ∧
  (∀ t, 36 ≤ t → ∀ i, Ready (c.run s t i) (generation s i) (tag s i))

variable {s : Seat → State 1} {t : Nat}

theorem steady (f q w) (ok : ∀ i, Free (s i)) (on : 1 ≤ t) (i) :
    ((circuit f q w).run s t i).phase = ((circuit f q w).run (Circuit.cold 1) t i).phase := by
  let c := circuit f q w
  by_cases late : 3 ≤ t
  · have eq := (c.restart ok).mp (compatible f q w s) t late i
    have ph := congrArg State.phase eq
    exact ph
  obtain rfl|rfl : t = 1 ∨ t = 2 := by omega
  · change (Machine.resume (c.program i) (s i) (c.count i) [c.raw s 0 i]).phase = _
    rw [(ok i).first]
    rfl
  change (Machine.resume (c.program i) (s i) (c.count i) [c.raw s 1 i,c.raw s 0 i]).phase =
    (Machine.actual 1 (c.program i) (c.count i)
      [c.raw (Circuit.cold 1) 1 i,c.raw (Circuit.cold 1) 0 i]).phase
  rw [(ok i).same,Machine.shift,Machine.shift]
  rfl

theorem running (p : Part) : ∀ a b, 1 < p.doneAt a b := by
  cases p
  · rename_i r x
    cases r <;> cases x <;> decide +kernel
  decide +kernel

theorem read_at (f q w) (ok : ∀ i, Free (s i)) (on : 1 ≤ t) (i) :
    let p := device f q i
    let a := first q
    let b := second f q
    read ((circuit f q w).run s t i).phase = view t (p.answer a b,p.doneAt a b) := by
  dsimp only
  rw [steady f q w ok on]
  by_cases early : t = 1
  · subst t
    rw [view,if_pos (running (device f q i) _ _)]
    rfl
  rw [bridge]
  have h := ((inputs f q w t).prediction (device f q i) (by rw [size]; omega)).2
  rw [size] at h
  unfold view read
  dsimp only
  split at h
  · rename_i e
    rw [if_pos h,if_pos e]
  rename_i e
  rw [h,if_neg e]
  unfold status
  split <;> rfl

theorem certified (f q w) (ok : ∀ i, Free (s i)) :
    Report f q s w (window f q) (predicted f q) := by
  refine ⟨pair_read f q w ok,?_,fun _ late => complete f q w ok late⟩
  intro t on
  have devices : observe f q = (order q).map (device f q) := by
    simp only [observe,order,List.map_append,List.map_map,List.map_cons,List.map_nil]
    rfl
  rw [predicted,devices,List.map_map,List.map_map]
  apply congrArg (fun g : Seat → Option Phase => (order q).map g)
  funext i
  exact read_at f q w ok on i

def Consecutive (f : Plan) (q r : Trial) (a : Window) (b : Answers)
    (d : Window) (e : Answers) :=
  ∀ s : Seat → State 1, (∀ i, Free (s i)) → (∀ i, tag s i ≠ 65535#16) →
  ∀ u v t z gap, 36 ≤ t →
    let next := afterVote f q u s t z gap
    (circuit f q u).program = (circuit f r v).program ∧
    Report f q s u a b ∧
    (∀ i, Free (next i) ∧ (next i).transfer = tag s i ∧ (next i).generation = generation s i) ∧
    Report f r next v d e

theorem consecutive {f q r a b d e}
    (h : window f q = a) (j : predicted f q = b)
    (k : window f r = d) (l : predicted f r = e) :
    Consecutive f q r a b d e := by
  subst a b d e
  intro s ok room u v t z gap late
  have armed := reusable f q u ok late room z gap r v
  refine ⟨unchanged ..,certified f q u ok,?_,certified f r v (fun i => (armed i).1)⟩
  intro i
  have same := retired f q u ok late z gap i
  exact ⟨(armed i).1,same.2,same.1⟩

end Pinwheel.Collective.Seven.Forward
