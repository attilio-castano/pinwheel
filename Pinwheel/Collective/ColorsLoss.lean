import Pinwheel.Collective.ColorsExponential

/-! A full-coverage collision must already occur in a single
all-pass run terminated by an R. Its terminator is fixed across inputs. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m i j : Nat} {u v : List Bool} {w : Word n}

def Lost (k : Nat) (u : List Bool) :=
  ∃ i j, i < k ∧ j < k ∧ i ≠ j ∧ run k i u = run k j u

def Selective (k : Nat) (w : Word n) :=
  Lost k (read w full) ∧ ∀ x, x ≠ full → Returns k (read w x)

theorem Lost.tail (bad : Lost k (u++v)) (ok : Returns k u) : Lost k v := by
  obtain ⟨i,j,p,q,ne,eq⟩ := bad
  rw [join,join] at eq
  exact ⟨_,_,ok.inside i p,ok.inside j q,fun h => ne (ok.distinct _ _ p q h),eq⟩

theorem Lost.prefix (bad : Lost k u) (ok : Returns k v) : Lost k (v++u) := by
  obtain ⟨i,j,p,q,ne,eq⟩ := bad
  obtain ⟨a,lt,rfl⟩ := ok.onto p
  obtain ⟨b,le,rfl⟩ := ok.onto q
  exact ⟨_,_,lt,le,fun h => ne (congrArg (fun x => run k x v) h),by rwa [join,join]⟩

theorem Lost.more (bad : Lost k u) (v : List Bool) : Lost k (u++v) := by
  obtain ⟨i,j,p,q,ne,eq⟩ := bad
  exact ⟨_,_,p,q,ne,by rw [join,join,eq]⟩

theorem pass_unique (hk : 3 ≤ k) (hi : i ≤ k) (hj : j ≤ k)
    (eq : run k i (on m) = run k j (on m)) : i = j := by
  induction m generalizing i j
  · exact eq
  rename_i m ih
  rw [on,List.replicate_succ] at eq
  have one (q : Nat) : move k q true ≤ k := by simp [move]; grind
  have h := ih (one i) (one j) eq
  simp only [move,if_true] at h
  grind

theorem inside (hk : 3 ≤ k) (u : List Bool) (q : Nat) :
    run k q (u++[false]) < k := by
  rw [join]
  simp [run,move]
  grind

theorem cut (hk : 3 ≤ k) (h : Returns k ((u++[false])++v)) :
    Returns k (u++[false]) := by
  refine ⟨fun q _ => inside hk u q,?_⟩
  intro i j p q e
  apply h.distinct _ _ p q
  rw [join,e,← join]

theorem fixedZero {g : Flag n} (zero : g.val full = false) : g = const false := by
  apply Subtype.ext
  funext x
  have h := g.property x full
  have same : unite x full = full := by funext i; simp [unite,full]
  rw [same,zero,Bool.or_false] at h
  exact h.symm

theorem firstRun (w : Word n) :
    read w full = on w.length ∨
      ∃ a b : Word n, w = a ++ [const false] ++ b ∧ read a full = on a.length := by
  induction w
  · exact Or.inl rfl
  rename_i g w ih
  cases h : g.val full
  · exact Or.inr ⟨[],w,by rw [fixedZero h]; rfl,rfl⟩
  rcases ih with done | ⟨a,b,rfl,eq⟩
  · left
    rw [List.length_cons,on,List.replicate_succ]
    change g.val full :: read w full = _
    rw [h,done]
    rfl
  refine Or.inr ⟨g::a,b,rfl,?_⟩
  rw [List.length_cons,on,List.replicate_succ]
  change g.val full :: read a full = _
  rw [h,eq]
  rfl

@[simp] theorem stopRead (a b : Word n) (x : SetOf n) :
    read (a ++ [const false] ++ b) x = read a x ++ [false] ++ read b x := by
  rw [seq,seq]
  rfl

end Pinwheel.Collective.Colors
