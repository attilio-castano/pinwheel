import Pinwheel.Collective.HallFrontier

/-! One reversed scalar per stage. All the membership bits can
be read by comparing output times with the local release times. -/
namespace Pinwheel.Collective.Hall

open Classical Allocation Ordinal
open Options (hits)
variable {n m i j k g d w c : Nat} {x y z p q a : Allocation.Stream} {b : Bid}
variable {bs : List Bid} {rows : List Allocation.Stream}
variable {mark tag : List Bool} {upper : Bool} {v : Nat}
variable {s r l t h : Nat} {u : Job} {js : List Job}

def hold (h w s : Nat) := if h ≤ s then max s w else s

def head : List Nat → Nat
  | [] => 0
  | v::_ => v

def read (n : Nat) : List Job → List Nat → List Bool
  | u::js, s::ts => decide (n-u.start ≤ s) :: read n js ts
  | _, _ => []

inductive Return (upper : Bool) (n : Nat) : Allocation.Stream → List Job → List Nat → Prop
  | nil (x : Allocation.Stream) : Return upper n x [] []
  | step {x : Allocation.Stream} {u : Job} {js : List Job} {ts : List Nat} {j : Nat} :
      At ((u.bid n).ask x) (rank upper u.units) j →
      Return upper n ((u.bid n).out x) js ts →
      Return upper n x (u::js) (hold (n-j) (n-u.start) (head ts) :: ts)

def Summary (n : Nat) (js : List Job) (p : Allocation.Stream) (s : Nat) :=
  ∀ j, j < n → (∀ u ∈ js, j < u.stop) → (p j ↔ n-j ≤ s)

variable {ts : List Nat}

theorem Summary.prev (r : Summary n js p s) (ord : ∀ v ∈ js, u.stop ≤ v.stop) :
    Frontier n (u.bid n).wants p s := by
  intro j lt want
  apply r j lt
  intro v h
  have := ord v h
  simp only [Job.bid] at want
  omega

theorem Summary.skip (r : Summary n js p s) : Summary n (u::js) p s := by
  exact fun j lt all => r j lt (fun v h => all v (List.mem_cons_of_mem u h))

theorem Summary.add (r : Summary n js p s) :
    Summary n (u::js) (either (u.bid n).wants p) (max s (n-u.start)) := by
  intro j lt all
  have stop := all u List.mem_cons_self
  have later := r.skip j lt all
  simp only [either,Job.bid,later]
  omega

theorem hold.read (fit : h ≤ w) : w ≤ hold h w s ↔ h ≤ s := by
  unfold hold
  split <;> omega

theorem Return.decode (run : Return upper n x js ts) (ok : Deadlines js) :
    ∃ p w, Sweep upper n x (agenda n js) (read n js ts) p w ∧ Summary n js p (head ts) := by
  induction run
  · refine ⟨_,_,.nil _,?_⟩
    intro j lt _
    simp only [head]
    exact iff_of_false id (by omega)
  rename_i x u js ts j event rest ih
  obtain ⟨ord,ordered⟩ := ok
  obtain ⟨p,w,sweep,r⟩ := ih ordered
  have choose := (r.prev ord).pick (x := x) (upper := upper) event
  have live := event.1.2
  simp only [Job.bid] at live
  have fit : n-j ≤ n-u.start := by omega
  simp only [read,hold.read fit]
  by_cases yes : n-j ≤ head ts
  · simp only [decide_eq_true yes,hold,if_pos yes]
    exact ⟨_,_,sweep.add (choose.mpr yes),r.add⟩
  simp only [decide_eq_false yes,hold,if_neg yes]
  exact ⟨_,_,sweep.skip (mt choose.mp yes),r.skip⟩

end Pinwheel.Collective.Hall
