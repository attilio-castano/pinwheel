import Pinwheel.Collective.ArithmeticPowers

/-! Three forward steps including the start meet three backward
steps on five phases. Rule out a free involution by counting pairs. -/
namespace Pinwheel.Collective.Arithmetic

open Feedback
open Feedback.Weight (charge)

variable {n : Nat} {x y : Colors.SetOf n} {u v w : List Bool}
variable {i j q : Digit} {a b c f g : Motion} {h z r s : Int}
variable {k l : Nat} {d e : Bool → Int} {t : Bool}

def Transitive (F : Motion → Prop) := ∀ i j, ∃ a, F a ∧ a.dest i = j

def Mobile (a : Motion) := Transitive (Commutes a)

def orbit (a : Motion) (q k : Digit) := (power a k.val).dest q

def Cycle (a : Motion) := ∀ q, Function.Surjective (orbit a q)

theorem full {p : Op} (h : Function.Surjective p) : Function.Injective p := by
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice h
  have inj : Function.Injective r := Function.LeftInverse.injective (f := r) (g := p) hr
  have all := Colors.onto (k := 5) (by decide) inj
  intro i j eq
  obtain ⟨i,rfl⟩ := all i
  obtain ⟨j,rfl⟩ := all j
  rw [hr,hr] at eq
  rw [eq]

theorem Mobile.onto (h : Mobile a) : Function.Surjective a.dest := by
  intro i
  obtain ⟨b,ok,rfl⟩ := h (a.dest 0) i
  exact ⟨b.dest 0,(ok.point 0).symm⟩

theorem Cycle.mobile (h : Cycle a) : Mobile a := by
  intro i j
  obtain ⟨k,rfl⟩ := h i j
  exact ⟨power a k.val,Commutes.repeated (a := a) rfl _,rfl⟩

theorem Cycle.injective (h : Cycle a) : Function.Injective a.dest := by
  exact full h.mobile.onto

theorem Mobile.repeat (h : Mobile a) (k : Nat) : Mobile (power a k) := by
  intro i j
  obtain ⟨b,ok,eq⟩ := h i j
  exact ⟨b,(ok.symm.repeated _).symm,eq⟩

theorem Mobile.fixed (h : Mobile a) (fix : a.dest i = i) : a.dest = id := by
  funext j
  obtain ⟨b,ok,rfl⟩ := h i j
  exact (ok.point i).symm.trans (congrArg b.dest fix)

theorem involution (p : Op) (sq : ∀ i, p (p i) = i) : ∃ i, p i = i := by
  apply Classical.byContradiction
  intro no
  have inj : Function.Injective p := Function.LeftInverse.injective (g := p) sq
  let sign : Fee := ⟨fun _ i => if i.val < (p i).val then 1 else 0⟩
  have pair (i : Digit) : sign true i + sign true (p i) = 1 := by
    have ne : (p i).val ≠ i.val := fun h => no ⟨i,Fin.ext h⟩
    simp [sign,sq]
    split <;> split <;> omega
  have same := Five.through inj sign true
  simp only [Fee.sum,Fee.via_at] at same
  have a := pair 0
  have b := pair 1
  have c := pair 2
  have d := pair 3
  have e := pair 4
  omega

theorem triples (m : Mobile a) (ne : a.dest ≠ id) (i : Digit) :
    [i,a.dest i,a.dest (a.dest i)].Nodup := by
  have first (j : Digit) : j ≠ a.dest j := fun e => ne (m.fixed e.symm)
  have second : i ≠ a.dest (a.dest i) := by
    intro eq
    have square : (power a 2).dest = id := (m.repeat 2).fixed (i := i) eq.symm
    obtain ⟨j,h⟩ := involution a.dest (fun j => congrFun square j)
    exact first _ h.symm
  simp [first,second]

theorem meet (u v : List Digit) (nu : u.Nodup) (nv : v.Nodup)
    (many : 5 < u.length + v.length) : ∃ i, i ∈ u ∧ i ∈ v := by
  apply Classical.byContradiction
  intro no
  have nd := List.nodup_append.mpr (And.intro nu (And.intro nv
    (fun i hi j hj eq => no ⟨j,eq ▸ hi,hj⟩)))
  have le := nd.length_le_of_subset (l₂ := List.finRange 5) (fun q _ => List.mem_finRange q)
  rw [List.length_append,List.length_finRange] at le
  omega

theorem Mobile.cycle (m : Mobile a) (ne : a.dest ≠ id) : Cycle a := by
  intro i j
  obtain ⟨z,rfl⟩ := m.onto j
  obtain ⟨s,rfl⟩ := m.onto z
  obtain ⟨q,h,k⟩ := meet _ _ (triples m ne i) (triples m ne s) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h k
  rcases h with rfl | rfl | rfl <;> rcases k with e | e | e
  · exact ⟨2,congrArg a.dest (congrArg a.dest e)⟩
  · exact ⟨1,congrArg a.dest e⟩
  · exact ⟨0,e⟩
  · exact ⟨3,congrArg a.dest (congrArg a.dest e)⟩
  · exact ⟨2,congrArg a.dest e⟩
  · exact ⟨1,e⟩
  · exact ⟨4,congrArg a.dest (congrArg a.dest e)⟩
  · exact ⟨3,congrArg a.dest e⟩
  · exact ⟨2,e⟩

theorem transitive {F : Motion → Prop} (all : Transitive F)
    (com : ∀ a b, F a → F b → Commutes a b) :
    ∃ a, F a ∧ Cycle a ∧ ∀ b, F b → Commutes a b := by
  obtain ⟨a,fa,toOne⟩ := all 0 1
  have m : Mobile a := by
    intro i j
    obtain ⟨b,fb,eq⟩ := all i j
    exact ⟨b,com _ _ fa fb,eq⟩
  refine ⟨a,fa,m.cycle ?_,fun b => com _ _ fa⟩
  intro same
  rw [same] at toOne
  contradiction

theorem Cycle.lap (h : Cycle a) : (power a 5).dest = id := by
  funext i
  obtain ⟨⟨k,hk⟩,e⟩ := h i ((power a 5).dest i)
  cases k
  · exact e.symm
  rename_i k
  have eq : orbit a i ⟨k,by omega⟩ = orbit a i 4 := h.injective e
  have same := full (h i) eq
  have := congrArg Fin.val same
  simp at this
  omega

end Pinwheel.Collective.Arithmetic
