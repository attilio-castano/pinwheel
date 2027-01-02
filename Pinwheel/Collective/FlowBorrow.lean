import Pinwheel.Collective.FlowLend

/-! The middle pulse is compulsory. The other two are needed only
when a data-dependent witness exists among the receivers. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex

variable {ι : Type} {g l : List ι} {b : Bool} {j : ι}
  {p : States (Site ι)} {z : States ι}
  {a : Bool} {d r : Site ι → Bool}

def copies : Site ι → Bool
  | .now _ => true
  | _ => false

def signal (a : Bool) (l r : Site ι → Bool) : Action (Site ι) :=
  { lamp a r with offer := fun i => if l i then (if a then .left else .right) else .silent }

def gather (g : List ι) (p : States (Site ι)) (l : Site ι → Bool) :=
  (rack g).any (fun i => !off (p i) && l i)

def middle (ι : Type) := signal (ι:=ι) true copies oldOnly
def check (ι : Type) := signal (ι:=ι) false copies Screen.nobody
def last (ι : Type) := signal (ι:=ι) true data data

theorem gather_iff : gather g p d = true ↔ ∃ i ∈ rack g, p i = .live ∧ d i = true := by
  simp [gather,List.any_eq_true,off]

theorem heardVote : vote (rack g) (signal a d r) p =
    if gather g p d then ⟨a,!a⟩ else empty := by
  have s (i : Site ι) : (offers (signal a d r) p i == .left) = (a && (!off (p i) && d i)) := by
    cases a <;> cases e : off (p i) <;> cases v : d i <;> simp [offers,signal,state,e,v]
  have t (i : Site ι) : (offers (signal a d r) p i == .right) = (!a && (!off (p i) && d i)) := by
    cases a <;> cases e : off (p i) <;> cases v : d i <;> simp [offers,signal,state,e,v]
  rw [vote]
  simp only [s,t]
  have n : (rack g).any (fun _ => false) = false := by simp
  cases a <;> simp only [Bool.not_false,Bool.true_and,Bool.false_and,Bool.not_true,n,gather]
  all_goals cases (rack g).any (fun i => !off (p i) && d i) <;> rfl

theorem withVoice (e : gather g p d = true) :
    next (rack g) (signal a d r) p = pulse a r p := by
  funext i
  rw [next,heardVote,e]
  rfl

theorem localB (s : Phase) (h : s ≠ .a5) :
    reduce (update s empty ⟨false,true⟩ empty) =
      reduce (update s ⟨false,true⟩ ⟨false,true⟩ empty) := by
  cases s <;> first | rfl | contradiction

theorem quietB (e : ∀ i, p i = .a5 → gather g p copies = true) :
    MovesAt (rack g) p [check ι] (pulse false Screen.nobody p) := by
  intro i
  change reduce (next (rack g) (signal false copies Screen.nobody) p i) = _
  cases s : gather g p copies
  · rw [next,heardVote,s]
    exact localB _ (fun h => Bool.false_ne_true (s.symm.trans (e i h)))
  rw [withVoice s]

theorem nonPilot {i : Site ι} (c : Covers g) (t : data i = true) : i ∈ rack g := by
  cases i <;> simp [data,rack,c _] at *

theorem quietA (c : Covers g) (e : ∀ i, p i ≠ .a4 ∧ p i ≠ .a5) :
    MovesAt (rack g) p [last ι] (pulse true data p) := by
  intro i
  change reduce (next (rack g) (signal true data data) p i) = _
  by_cases h : gather g p data = true
  · rw [withVoice h]
  have k : p i = .live → data i = false := fun u => Bool.eq_false_iff.mpr fun t =>
    h (gather_iff.mpr ⟨i,nonPilot c t,u,t⟩)
  rw [next,heardVote,if_neg h]
  obtain ⟨a,b⟩ := e i
  rw [pulse]
  cases m : p i <;> first | rfl | contradiction | simp [signal,lamp,k m,update,empty]

end Pinwheel.Collective.Flow.Capture
