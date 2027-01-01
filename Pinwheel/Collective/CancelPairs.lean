import Pinwheel.Collective.CancelReceipt

/-! Joint presences count cancellations exactly for reciprocal programs with at most one effective pair per slot. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

def send (u : Action ι) (xs : List ι) : Pair :=
  ⟨xs.any (fun i => u.offer i == .left),xs.any (fun i => u.offer i == .right)⟩

def log : List (Action ι) → List ι → List Pair
  | [],_ => []
  | u::w,xs => send u xs :: log w (stage u xs)

def pairs (w : List (Action ι)) (xs : List ι) := (log w xs).countP accept

def narrow : List (Action ι) → List ι → Prop
  | [],_ => True
  | u::w,xs => (quiet u xs ∨ ∃ x y, Edge u xs x y) ∧ narrow w (stage u xs)

theorem Small.narrow (h : Small w xs) : Cancel.narrow w xs := by
  induction w generalizing xs
  · trivial
  rename_i u w ih
  exact ⟨h.split,ih (h.tail (shrinks u xs) (safe u xs))⟩

theorem words (h : held w) (p : present g s xs) : (play g s w).words = log w xs := by
  induction w generalizing s xs
  · rfl
  rename_i u w ih
  rw [play,log]
  change vote g u s :: (play g (next g u s) w).words = _
  rw [joined p,ih (fun a m => h a (.tail _ m)) (p.stage (h u (.head _)))]
  rfl

theorem paid (t : Nat) (fs : List Pair) : total (fun _ => full) t fs = fs.countP accept := by
  induction fs generalizing t
  · rfl
  rename_i f fs ih
  rw [total,ih,List.countP_cons]
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> simp [Duplex.meets,accept,full,Nat.add_comm]

theorem one (u : Action ι) (w : List (Action ι)) (xs : List ι) :
    pairs (u::w) xs = (accept (send u xs)).toNat + pairs w (stage u xs) := by
  unfold pairs
  rw [log,List.countP_cons]
  cases accept (send u xs) <;> simp [Nat.add_comm]

theorem links (k : ι → Offer) (i j : ι) :
    arrow (duel k) i j = true ↔
      (k i = .left ∧ k j = .right) ∨ (k i = .right ∧ k j = .left) := by
  unfold arrow duel
  dsimp only
  cases k i <;> cases k j <;> decide +kernel

theorem accepted (k : ι → Offer) (xs : List ι) :
    accept (send (duel k) xs) = true ↔ ¬quiet (duel k) xs := by
  simp only [accept,send,Bool.and_eq_true,List.any_eq_true,quiet]
  change (∃ i ∈ xs, (k i == .left) = true) ∧ (∃ i ∈ xs, (k i == .right) = true) ↔ _
  simp [←Bool.not_eq_true,links]
  grind

theorem conservation (d : duels w) (h : narrow w xs) (nod : xs.Nodup) :
    (run w xs).length + 2 * pairs w xs = xs.length := by
  induction w generalizing xs
  · simp [run,pairs,log]
  rename_i u w ih
  obtain ⟨k,rfl⟩ := d u (.head _)
  have a := ih (fun v m => d v (.tail _ m)) h.2 (List.filter_sublist.nodup nod)
  rw [run,one]
  rcases h.1 with q|⟨x,y,e⟩
  · have no := Bool.eq_false_iff.mpr (mt (accepted k xs).mp (fun e => e q))
    rw [no,Bool.toNat_false]
    rw [fixed q] at a ⊢
    omega
  have yes := (accepted k xs).mpr (fun q => by
    have := (e.links _ e.a _ e.b).mpr (.inl ⟨rfl,rfl⟩)
    rw [q _ e.a _ e.b] at this
    contradiction)
  rw [yes,Bool.toNat_true]
  have := e.cost nod
  omega

end Pinwheel.Collective.Cancel
