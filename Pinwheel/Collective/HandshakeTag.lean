import Pinwheel.Collective.DuplexPolicy

/-! Remember which offer succeeded. An idle command can release just one side of every previous handshake. -/
namespace Pinwheel.Collective.Handshake

open Duplex
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {s : States ι} {k : ι → Offer} {i : ι} {f : Pair}

def duel (k : ι → Offer) : Action ι :=
  ⟨k,fun i => ⟨k i == .right,k i == .left⟩,full⟩

def side : Phase → Offer
  | .live => .silent
  | .a4 | .a5 => .right
  | .b6 | .b7 => .left

abbrev Live (ι : Type) := ι → Bool

def free (s : States ι) : Live ι := fun i => !off (s i)

def replies (g : Group ι) (l : Live ι) (k : ι → Offer) : Pair :=
  ⟨g.any (fun i => l i && k i == .left),g.any (fun i => l i && k i == .right)⟩

def accept (f : Pair) := f.left && f.right

def act (g : Group ι) (l : Live ι) (k : ι → Offer) : Live ι :=
  fun i => l i && (!accept (replies g l k) || k i == .silent)

def belongs (c : Pair) : Offer → Bool
  | .silent => false
  | .left => c.left
  | .right => c.right

def unlock (c : Pair) : Action ι := rest ⟨!c.right,!c.left⟩

theorem marked (s : Phase) : (side s == .silent) = !off s := by
  cases s <;> rfl

theorem release (g : Group ι) (s : States ι) (c : Pair) (i : ι) :
    side (next g (unlock c) s i) =
      if belongs c (side (s i)) then .silent else side (s i) := by
  rw [next,unlock,idle_vote]
  rcases c with ⟨x,y⟩
  cases s i <;> cases x <;> cases y <;> rfl

theorem votes (g : Group ι) (s : States ι) (k : ι → Offer) :
    vote g (duel k) s = replies g (free s) k := by
  unfold vote replies
  congr 2
  all_goals funext i
  all_goals simp [offers,state,duel,free]
  all_goals split <;> simp_all

theorem active {l : Live ι} (hi : i ∈ g) (on : l i = true)
    (speaks : k i ≠ .silent) : belongs (replies g l k) (k i) = true := by
  cases eq : k i
  · contradiction
  · exact List.any_eq_true.mpr ⟨i,hi,by simp [on,eq]⟩
  · exact List.any_eq_true.mpr ⟨i,hi,by simp [on,eq]⟩

theorem change (p : Phase) (r : Offer) (f : Pair)
    (says : (!off p) = true → r ≠ .silent → belongs f r = true) :
    side (update p f full ⟨r == .right,r == .left⟩) =
      if off p then side p else if accept f then r else .silent := by
  rcases f with ⟨x,y⟩
  cases p <;> cases r <;> cases x <;> cases y <;>
    first | rfl | exact absurd (says rfl (by decide)) (by decide)

theorem tag (hi : i ∈ g) (s : States ι) (k : ι → Offer) :
    side (next g (duel k) s i) =
      if off (s i) then side (s i)
      else if accept (replies g (free s) k) then k i else .silent := by
  rw [next,votes]
  exact change _ _ _ (fun h e => active hi h e)

theorem step (hi : i ∈ g) (s : States ι) (k : ι → Offer) :
    free (next g (duel k) s) i = act g (free s) k i := by
  unfold act
  rw [free,←marked,tag hi]
  cases a : off (s i) <;> cases v : accept (replies g (free s) k) <;>
    simp [marked,show free s i = !_ by rfl,a]

end Pinwheel.Collective.Handshake
