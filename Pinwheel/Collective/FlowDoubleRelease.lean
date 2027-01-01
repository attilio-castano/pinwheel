import Pinwheel.Collective.FlowTrioMinimum

/-! The first early vote after any late-only computation. If both
holds expire on a miss, a permutation is impossible at every width ≥ 2. -/
namespace Pinwheel.Collective.Flow.Basis

open Duplex Screen

variable {ι : Type} {g : List ι} {x p d : Mask ι} {i j : ι}
  {s : Mask ι → Pool ι}

def remembers (s : Mask ι → Pool ι) := ∀ x i, s x i = .early ↔ x i = false

def both (p d : Mask ι) := fuse (Core.A false p d).emit flush

def result (g : List ι) (s : Mask ι → Pool ι) (p d : Mask ι) (x : Mask ι) :=
  step g (both p d) (s x)

theorem writes (r : remembers s) : result g s p d x =
    enroll (if any g (s x) p then fun k => x k && !(free (s x k) && d k) else everybody) := by
  have l : (answers g (both p d) (s x)).left = any g (s x) p :=
    early_vote (v:=⟨p,d⟩) (pay:=false)
  have t : (answers g (both p d) (s x)).right = false := by
    simp [answers,both,fuse,send,Core.A,Core.Op.emit,issue]
    grind
  funext j
  have h := r x j
  rw [result,step]
  generalize answers g _ _ = v at *
  cases e : s x j <;> cases m : any g (s x) p <;> simp only [both,Core.A,Core.Op.emit,issue,advance,
    fuse,flush,free,enroll,showAt,everybody,nobody,Bool.false_eq_true,if_false,if_true,t,l] <;> grind

theorem none (r : remembers s) : result g s p d nobody = enroll everybody := by
  have h : any g (s nobody) p = false := by
    simp [←Bool.not_eq_true,any_iff]
    exact fun j _ e => False.elim (Hold.noConfusion (e.symm.trans ((r nobody j).mpr rfl)))
  rw [writes r,h]; rfl

theorem needed (r : remembers s) (inj : Function.Injective (result g s p d)) (ne : x ≠ nobody) :
    any g (s x) p = true := by
  cases e : any g (s x) p
  · exact False.elim <| ne <| inj <| by rw [none r,writes r,e]; rfl
  rfl

variable [DecidableEq ι]

theorem drops (r : remembers s) (inj : Function.Injective (result g s p d)) (m : d i = true) :
    result g s p d (solo i) = enroll nobody := by
  have a := needed r inj (x:=solo i) (by intro h; simpa [solo,nobody] using congrFun h i)
  rw [writes r,a,if_pos rfl]
  obtain ⟨j,_,e,_⟩ := any_iff.mp a
  have t : j = i := by
    have h := r (solo i) j
    simpa [e,solo] using h
  subst j
  congr 1
  funext k
  by_cases u : k = i
  · simp [u,solo,m,free,e,nobody]
  simp [solo,show (k == i) = false by simp [u],nobody]

theorem at_most_one (r : remembers s) (inj : Function.Injective (result g s p d))
    (m : d i = true) (n : d j = true) : i = j := by
  have e := inj ((drops r inj m).trans (drops r inj n).symm)
  simpa [solo] using congrFun e i

theorem lost (r : remembers s) (e : i ≠ j) :
    ¬ Function.Injective (result g s p d) := by
  intro inj
  have h : (everybody : Mask ι) ≠ nobody := fun u => Bool.false_ne_true (congrFun u i).symm
  have k := needed r inj h
  have active : ∃ j, free (s everybody j) = true ∧ d j = true := by
    apply Classical.byContradiction
    intro l
    apply h
    apply inj
    rw [none r,writes r,k,if_pos rfl]
    congr 1
    funext a
    have y : ¬(free (s everybody a) = true ∧ d a = true) := fun t => l ⟨a,t⟩
    simp [everybody]
    grind
  obtain ⟨z,f,a⟩ := active
  have u : opposite d ≠ nobody := by
    intro t
    have q (l : ι) : d l = true := by simpa [opposite,nobody] using congrFun t l
    exact e (at_most_one r inj (q i) (q j))
  have val : result g s p d everybody = result g s p d (opposite d) := by
    rw [writes r,k,if_pos rfl,writes r,needed r inj u,if_pos rfl]
    congr 1
    funext l
    by_cases b : d l = true
    · rw [at_most_one r inj b a]
      simp [opposite,f,a]
    simp [opposite,everybody,b]
  have y := congrFun (inj val) z
  simp [everybody,opposite,a] at y

end Pinwheel.Collective.Flow.Basis
