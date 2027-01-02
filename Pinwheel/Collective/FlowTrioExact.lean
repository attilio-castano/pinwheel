import Pinwheel.Collective.FlowTrioQuiet

/-! Even with release of a silent side, a choice of only two types
cannot implement the controlled flip at every width. -/
namespace Pinwheel.Collective.Flow.Basis

open Duplex Screen

variable {v : List (Sched Bool)} {ps : List Kind}

def scheduled (v : List (Sched Bool)) :=
  ∀ y, runs sites enroll v y = enroll (goal y)

theorem needsLate (a : scheduled v) : ∃ b, (true,b,false) ∈ cost v := by
  apply Classical.byContradiction
  intro k
  have e (t : Sched Bool) (m : t ∈ v) : t.vote.late = false := by
    apply Bool.eq_false_iff.mpr
    intro z
    exact k ⟨t.vote.keep,List.mem_map.mpr ⟨t,m,by simp [Sched.kind,Sched.quiet,z]⟩⟩
  have r : realizes (v.map Sched.vote) := by
    intro x
    have l := a x
    rw [runs,strips e (by intro j; simp [enroll,showAt,nobody]; split <;> decide)] at l
    exact l
  obtain ⟨u,m,h⟩ := List.mem_map.mp (late r)
  obtain ⟨q,g,rfl⟩ := List.mem_map.mp m
  simp [profile,e q g] at h

theorem needsEarly (a : scheduled v) : ∃ r, (false,false,r) ∈ cost v := by
  apply Classical.byContradiction
  intro k
  have h : sealedA (v.map Sched.act) := by
    intro t m
    obtain ⟨q,n,rfl⟩ := List.mem_map.mp m
    have e : q.vote.late ≠ false ∨ q.vote.keep ≠ false := by
      apply Classical.byContradiction
      intro p
      exact k ⟨q.quiet,List.mem_map.mpr ⟨q,n,by unfold Sched.kind; grind⟩⟩
    simp [Sched.act,Core.Op.emit,fuse,flush]
    grind
  have b : runs sites enroll v nobody false = .early := permanent (j:=false) h sites (s:=enroll nobody) rfl
  rw [a,changes] at b
  contradiction

theorem regular (a : scheduled v) (f : cost v ⊆ ps) (k : ∀ q ∈ v, q.quiet = false) : 3 ≤ ps.length := by
  let forgetB := fun u : Kind => (u.1,u.2.1)
  have p : v.map Sched.act = (v.map Sched.vote).map Core.Op.emit := by
    rw [List.map_map]
    exact List.map_congr_left fun q m => by simp [Sched.act,k _ m]
  have h : realizes (v.map Sched.vote) := by
    intro x
    have r := a x
    rw [runs,p] at r
    exact r
  have m : (v.map Sched.vote).map profile ⊆ ps.map forgetB := by
    intro u w
    obtain ⟨q,r,rfl⟩ := List.mem_map.mp w
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp r
    exact List.mem_map.mpr ⟨j.kind,f (List.mem_map.mpr ⟨j,b,rfl⟩),rfl⟩
  simpa using minimum h m

theorem sorted (a : scheduled v) : ∃ b r, (false,b,r) ∈ cost v ∧ (b,r) ≠ (false,true) := by
  have h : remembers (enroll (ι:=Bool)) := by
    intro y i
    cases t : y i <;> simp [enroll,showAt,t,nobody]
  have t : Function.Injective (runs sites enroll v) := by
    intro x y k
    rw [a,a] at k
    have p := congrArg goal (congrArg enabled k)
    rwa [enter,enter,gate,gate] at p
  obtain ⟨_,r⟩ := needsEarly a
  obtain ⟨q,m,e⟩ := List.mem_map.mp r
  exact different h (i:=false) (j:=true) (by decide) t ⟨q,m,congrArg Prod.fst e⟩

theorem threeKinds (f : cost v ⊆ ps) {a b t r y : Bool}
    (l : (true,y,false) ∈ cost v) (u : (false,a,t) ∈ cost v)
    (w : (false,b,r) ∈ cost v) (k : (a,t) ≠ (b,r)) : 3 ≤ ps.length := by
  let xs : List Kind := [(true,y,false),(false,a,t),(false,b,r)]
  have h : xs.Nodup := by simpa [xs] using k
  have m : xs ⊆ ps := by
    intro p e
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl
    · exact f l
    · exact f u
    exact f w
  exact h.length_le_of_subset m

theorem quiet_minimum (a : scheduled v) (f : cost v ⊆ ps) : 3 ≤ ps.length := by
  by_cases k : ∀ q ∈ v, q.quiet = false
  · exact regular a f k
  simp at k
  obtain ⟨q,m,r⟩ := k
  have t : (false,q.vote.keep,true) ∈ cost v := by
    have e : q.vote.late = false := by unfold Sched.quiet at r; grind
    exact List.mem_map.mpr ⟨q,m,by simp [Sched.kind,e,r]⟩
  obtain ⟨y,l⟩ := needsLate a
  cases h : q.vote.keep
  · rw [h] at t
    obtain ⟨_,_,e,n⟩ := sorted a
    exact threeKinds f l e t n
  obtain ⟨_,e⟩ := needsEarly a
  exact threeKinds f l e t (by simp [h])

end Pinwheel.Collective.Flow.Basis
