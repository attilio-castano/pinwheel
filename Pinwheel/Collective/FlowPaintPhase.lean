import Pinwheel.Collective.FlowReadPhase

/-! Three slots and just the site itself to write any of four phases.
All ready sites offer at the same time. Only the listeners differ. -/
namespace Pinwheel.Collective.Flow.Capture

open Duplex

variable {ι : Type} {g : List ι} {p q z : States ι} {d : ι → Bool} {a : Bool}
  {i j : ι} {v w : List (Action ι)} {u : Action ι}

def ink (a : Bool) (d : ι → Bool) : Action ι :=
  ⟨fun _ => if a then .left else .right,
   fun i => if a then ⟨d i,false⟩ else ⟨false,d i⟩,full⟩

def audible (g : List ι) (p : States ι) := g.any (fun i => !off (p i))

def paint (z : States ι) :=
  [ink true (fun i => z i == .a5), ink false (fun i => reduce (z i) == .b6),
    ink true (fun i => z i == .a4)]

theorem ink_vote :
    vote g (ink a d) p = if a then ⟨audible g p,false⟩ else ⟨false,audible g p⟩ := by
  have n : g.any (fun _ => false) = false := by simp
  have s (i : ι) : (offers (ink a d) p i == .left) = (a && !off (p i)) := by
    cases a <;> cases e : off (p i) <;> simp [offers,ink,state,e]
  have t (i : ι) : (offers (ink a d) p i == .right) = (!a && !off (p i)) := by
    cases a <;> cases e : off (p i) <;> simp [offers,ink,state,e]
  rw [vote]
  simp only [s,t]
  cases a <;> simp [audible,n]

theorem heard (c : i ∈ g) (e : p i = .live) : audible g p = true := by
  exact List.any_eq_true.mpr ⟨i,c,by rw [e]; rfl⟩

theorem stamp (c : i ∈ g) (e : p i = .live) :
    next g (ink a d) p i = if d i then (if a then .a4 else .b6) else .live := by
  rw [next,ink_vote,e,heard c e]
  cases a <;> cases h : d i <;> simp [update,ink,h]

theorem second (c : i ∈ g) :
    next g (ink false d) p i =
      match p i with
      | .live => if d i then .b6 else .live
      | .a4 | .a5 => .a5
      | .b6 | .b7 => if audible g p && p i == .b6 then .b6 else .b7 := by
  rw [next,ink_vote]
  cases e : p i
  · rw [heard c e]; cases h : d i <;> simp [ink,update,h]
  all_goals cases audible g p <;> rfl

theorem third (c : i ∈ g) :
    next g (ink true d) p i =
      match p i with
      | .live => if d i then .a4 else .live
      | .a4 => if audible g p then .a4 else .a5
      | .a5 => .a5
      | .b6 | .b7 => .b7 := by
  rw [next,ink_vote]
  cases e : p i
  · rw [heard c e]; cases h : d i <;> simp [ink,update,h]
  all_goals cases audible g p <;> rfl

theorem writes (c : Covers g) : MovesAt g initial (paint z) z := by
  intro i
  rw [arrive,paint,play,play,play,play]
  dsimp only
  rw [third (c i),second (c i),stamp (p:=initial) (c i) rfl]
  cases z i <;> rfl

theorem apart (x y r s t d f c : Pair) :
    update (update .live x y r) f c s = .a4 →
    update (update .live x y t) f c d ≠ .a5 := by
  grind [update]

theorem minimum (a : z i = .a4) (b : z j = .a5) (h : MovesAt g initial w z) :
    3 ≤ w.length := by
  have d := h i
  have e := h j
  rw [a] at d
  rw [b] at e
  have m : arrive g initial w i = .a4 := by cases x : arrive g initial w i <;> grind [reduce]
  have n : arrive g initial w j = .a5 := by cases x : arrive g initial w j <;> grind [reduce]
  rcases w with _|⟨q,_|⟨r,_|⟨u,w⟩⟩⟩
  · contradiction
  · simp only [arrive,play,next,initial] at n; grind [update]
  · simp only [arrive,play,next,initial] at m n
    exact (apart _ _ _ _ _ _ _ _ m n).elim
  simp

end Pinwheel.Collective.Flow.Capture
