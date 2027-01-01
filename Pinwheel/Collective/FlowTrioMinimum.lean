import Pinwheel.Collective.FlowSealed
import Pinwheel.Collective.FlowTrioLimits

/-! Every direct compiler that can perform even one particular reversible
two-bit gate needs three different combinations of side and renewal. -/
namespace Pinwheel.Collective.Flow.Basis

open Duplex Screen

variable {u : Core.Op Bool} {w : List (Core.Op Bool)} {s z : Pool Bool}
  {i : Bool} {x : Mask Bool} {h : Hold}

def goal (x : Mask Bool) := Four.controlled true false x

def realizes (w : List (Core.Op Bool)) := ∀ x, finalPool w x = enroll (goal x)

def profile (u : Core.Op Bool) := (u.late,u.keep)

def uses (w : List (Core.Op Bool)) (p : Bool × Bool) := p ∈ w.map profile

theorem gate : goal (goal x) = x := by
  exact Four.reversible (by decide)

theorem changes : enroll (goal nobody) false = .ready := by
  rfl

theorem early (a : realizes w) : uses w (false,false) := by
  apply Classical.byContradiction
  intro h
  have k : sealedA (w.map Core.Op.emit) := by
    intro t m
    obtain ⟨q,n,rfl⟩ := List.mem_map.mp m
    have e : profile q ≠ (false,false) := fun e => h (List.mem_map.mpr ⟨q,n,e⟩)
    simp [profile,Core.Op.emit] at e ⊢
    grind
  have u : finalPool w nobody false = .early := permanent (j:=false) k sites (s:=enroll nobody) rfl
  rw [a,changes] at u
  contradiction

theorem late (a : realizes w) : uses w (true,false) := by
  apply Classical.byContradiction
  intro h
  have k : keepsLate w := by
    intro q n
    have e : profile q ≠ (true,false) := fun e => h (List.mem_map.mpr ⟨q,n,e⟩)
    simp [profile,Core.Op.emit] at e ⊢
    grind
  have f : Function.Injective (finalPool w) := by
    intro x y e
    rw [a,a] at e
    have p := congrArg goal (congrArg enabled e)
    rwa [enter,enter,gate,gate] at p
  have m (y : Mask Bool) (j : Bool) : finalPool w y j ≠ .late := by
    rw [a]
    simp [enroll,showAt,nobody]
    split <;> decide
  have t := congrFun (congrFun (static k f m) nobody) false
  rw [a,changes] at t
  contradiction

theorem renewed (a : realizes w) : ∃ b, uses w (b,true) := by
  apply Classical.byContradiction
  intro h
  have k : ∀ u ∈ w, u.keep = false := by
    intro u m
    exact Bool.eq_false_iff.mpr fun e => h ⟨u.late,List.mem_map.mpr ⟨u,m,by simp [profile,e]⟩⟩
  have q : crossed (finalPool w nobody) (finalPool w (solo true)) := by
    rw [a,a]
    exact .inl ⟨by decide,rfl,rfl,by decide⟩
  have t := mandatory (s:=enroll nobody) (z:=enroll (solo true)) k q
  rcases t with l|r
  · exact l.1 rfl
  exact Hold.noConfusion r.2.2.1

theorem minimum {profiles : List (Bool × Bool)} (a : realizes w)
    (f : w.map profile ⊆ profiles) : 3 ≤ profiles.length := by
  obtain ⟨b,r⟩ := renewed a
  let xs := [(false,false),(true,false),(b,true)]
  have m : xs ⊆ profiles := by
    intro x h
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact f (early a)
    · exact f (late a)
    exact f r
  have d : xs.Nodup := by simp [xs]
  exact d.length_le_of_subset m

def vocabulary := [(false,false),(true,false),(true,true)]

theorem profiles {ι : Type} {v : List (Trio.Cmd ι)} :
    (v.map Trio.op).map (fun q => (q.late,q.keep)) ⊆ vocabulary := by
  intro q r
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp r
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  cases p <;> simp [Trio.op,Core.A,Core.B,vocabulary]

theorem exact_size : vocabulary.length = 3 ∧
    (∃ word, realizes word ∧ word.map profile ⊆ vocabulary) ∧
    ∀ word ps, realizes word → word.map profile ⊆ ps → 3 ≤ ps.length := by
  refine ⟨rfl,?_,fun _ _ a f => minimum a f⟩
  refine ⟨Trio.proper.map (Trio.rename (solo false)) |>.map Trio.op,?_,profiles⟩
  intro y
  classical
  have h := Trio.exchange (x:=y) covered (d:=solo false) (by
    exact ⟨fun e => Bool.false_ne_true (congrFun e false).symm,
      fun e => Bool.false_ne_true (congrFun e true)⟩)
  have k : InPlace.swap nobody (solo false) y = goal y := by
    have q := Four.all_panels y
    simp only [Four.panels,List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl|rfl|rfl <;> funext j <;> cases j <;>
        simp [InPlace.swap,funext_iff,nobody,solo,goal,Four.controlled,everybody,Bool.forall_bool]
  rw [k] at h
  exact h

end Pinwheel.Collective.Flow.Basis
