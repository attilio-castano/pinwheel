import Pinwheel.Collective.FlowSweepPhase

/-! Three global pulses around two sweeps. The sole B pulse without
an A renewal reads out the phase difference at the original sites. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex

variable {ι : Type} {g : List ι} {h : List (Site ι)} {z : States ι}
  {p : States (Site ι)} {a : Bool} {l : Site ι → Bool}

def start (z : States ι) : States (Site ι)
  | .source j => z j
  | _ => .live

def oldOnly : Site ι → Bool
  | .old _ => true
  | _ => false

def data : Site ι → Bool
  | .pilot => false
  | _ => true

def lamp (a : Bool) (l : Site ι → Bool) : Action (Site ι) :=
  ⟨fun
     | .pilot => if a then .left else .right
     | _ => .silent,
   fun j => ⟨l j,false⟩,⟨a,!a⟩⟩

def pulse (a : Bool) (l : Site ι → Bool) (p : States (Site ι)) : States (Site ι) :=
  fun i => update (p i) ⟨a,!a⟩ ⟨a,!a⟩ ⟨l i,false⟩

def read (z : States ι) : Site ι → Bool
  | .source j => z j == .a5
  | .old j => !off (z j)
  | .now j => z j == .live || z j == .b6 || z j == .b7
  | .pilot => true

theorem lights (c : Covers h) (t : p .pilot = .live) :
    vote h (lamp a l) p = ⟨a,!a⟩ := by
  have z (i : Site ι) : offers (lamp a l) p i =
      (if data i then .silent else if a then .left else .right) := by
    cases i <;> simp [offers,state,lamp,data,t,off]
  have e : ∃ x ∈ h, data x = false := ⟨.pilot,c _,rfl⟩
  cases a <;> simp [vote,z,e] <;> grind

theorem hit (c : Covers h) (t : p .pilot = .live) :
    MovesAt h p [lamp a l] (pulse a l p) := by
  intro i
  change reduce (next h (lamp a l) p i) = _
  rw [next,lights c t]
  rfl

theorem code {y : States ι} : read z = read y ↔ synced z y := by
  constructor
  · intro e i
    have a := congrFun e (.source i)
    have b := congrFun e (.old i)
    have d := congrFun e (.now i)
    cases k : z i <;> cases r : y i <;> simp [read,k,r,off,reduce] at a b d ⊢
  intro c
  funext j
  cases j
  all_goals first | rfl | (rename_i i; have q := c i)
  all_goals cases k : z i <;> cases r : y i <;> simp [read,k,r,off,reduce] at q ⊢ <;> rfl

variable [DecidableEq ι]

def word (g : List ι) :=
  g.map (record false) ++ [lamp true oldOnly] ++
  g.map (record true) ++ [lamp false Screen.nobody] ++ [lamp true data]

def opened (g : List ι) (z : States ι) :=
  pulse true oldOnly (marked false g (start z))

def known (g : List ι) (z : States ι) :=
  pulse false Screen.nobody (marked true g (opened g z))

def endAt (g : List ι) (z : States ι) := pulse true data (known g z)

theorem length : (word g).length = 2*g.length+3 := by
  simp [word]
  omega

theorem staged (c : Covers h) : MovesAt h (start z) (word g) (endAt g z) := by
  unfold word endAt known opened
  exact ((((sweep c rfl).trans (hit c rfl)).trans (sweep c rfl)).trans (hit c rfl)).trans (hit c rfl)

theorem stored (c : Covers g) : forget (endAt g z) = Screen.enroll (read z) := by
  funext i
  cases i
  all_goals first | rfl | rename_i j
  all_goals cases e : z j <;>
    simp only [Screen.enroll,Screen.showAt,forget,endAt,pulse,known,marked,opened,start,read,data,oldOnly,Screen.nobody,
      List.contains_iff_mem.mpr (c j),e] <;> rfl

theorem capture (c : Covers g) (r : Covers h) :
    forget (arrive h (start z) (word g)) = Screen.enroll (read z) := by
  exact (synced.drop (staged r)).trans (stored c)

end Pinwheel.Collective.Flow.Capture
