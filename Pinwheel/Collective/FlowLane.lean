import Pinwheel.Collective.FlowSharedWord

/-! Move a train of votes and renewals to the other half of the same slot. -/
namespace Pinwheel.Collective.Flow.Lane

open Duplex

variable {ι : Type} {g : List ι} {v : Vote ι}
  {s : Phase} {late k j d : Bool}
  {p : States ι}

def markAt (late k : Bool) : Pair := if late then ⟨true,k⟩ else ⟨k,true⟩

def pulseAt (late y : Bool) : Pair := if late then ⟨false,y⟩ else ⟨y,false⟩

def slot (late k : Bool) (v : Vote ι) : Action ι :=
  { issue late false v with keep := markAt late k }

def member (late : Bool) (s : Phase) :=
  if late then s = .live ∨ s = .b6 ∨ s = .b7 else s = .live ∨ s = .a4 ∨ s = .a5

def aligned (late : Bool) (p : States ι) := ∀ i, member late (p i)

def shift : Phase → Phase
  | .a4 => .b6
  | .a5 => .b7
  | s => s

theorem kept : slot late true v = issue late false v := by
  cases late <;> rfl

theorem local_vote : vote g (slot late k v) p = pulseAt late (any g (forget p) v.speakers) := by
  rw [←project_answers]
  change answers g (issue late false v) (forget p) = _
  cases late
  · rw [←early_vote (pay:=false)]
    simp [pulseAt,answers,send,issue]
    grind
  rw [←late_vote (pay:=false)]
  simp [pulseAt,answers,send,issue]
  grind

theorem listener {i : ι} : (slot late k v).drop i = pulseAt late (v.listeners i) := by
  rfl

theorem stays (a : member late s) :
    member late (update s (pulseAt late j) (markAt late k) (pulseAt late d)) := by
  cases late <;> grind [member,update,pulseAt,markAt]

theorem step (a : aligned late p) : aligned late (next g (slot late k v) p) := by
  intro i
  rw [next,local_vote,listener]
  exact stays (a i)

theorem muted : off (shift s) = off s := by
  cases s <;> rfl

theorem same_ask :
    any g (forget (shift ∘ p)) v.speakers = any g (forget p) v.speakers := by
  simp only [any]
  congr 1
  funext i
  simp [forget]
  cases p i <;> rfl

theorem move (a : member false s) :
    update (shift s) (pulseAt true j) (markAt true k) (pulseAt true d) =
      shift (update s (pulseAt false j) (markAt false k) (pulseAt false d)) := by
  cases s <;> cases j <;> cases k <;> cases d <;> first | rfl | simp [member] at a

theorem commute (a : aligned false p) :
    next g (slot true k v) (shift ∘ p) = shift ∘ next g (slot false k v) p := by
  funext i
  simp only [Function.comp_apply,next,local_vote,listener,same_ask]
  exact move (a i)

theorem same_bill {i : ι} : (offers (slot true k v) (shift ∘ p) i != .silent) =
    (offers (slot false k v) p i != .silent) := by
  simp [offers,slot,state,issue,muted]
  cases v.speakers i <;> cases off (p i) <;> rfl

abbrev Turn (ι : Type) := Bool × Vote ι

def send (late : Bool) (w : List (Turn ι)) :=
  w.map fun t => slot late t.1 t.2

def offset (f : Pair) : Pair := ⟨false,f.left⟩

def shifted (z : Summary ι) : Summary ι :=
  ⟨shift ∘ z.finish,z.words.map offset,z.relayHits,z.detectorHits⟩

theorem retime (w : List (Turn ι)) (a : aligned false p) :
    play g (shift ∘ p) (send true w) = shifted (play g p (send false w)) := by
  induction w generalizing p
  · rfl
  rename_i t w ih
  obtain ⟨c,v⟩ := t
  change play g _ (slot true c v :: send true w) = shifted (play g _ (slot false c v :: send false w))
  rw [play,play,commute a,ih (step a)]
  simp [shifted,local_vote,same_ask,offset,pulseAt]
  constructor <;> funext i
  · simp [payR,same_bill]
  simp [payD,commute a,muted]

end Pinwheel.Collective.Flow.Lane
