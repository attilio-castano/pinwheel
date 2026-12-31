import Pinwheel.Collective.ColorsWire

/-! Compile arbitrary permutations with one upward conditional
per nonterminal row, and just one final unconditional relabeling. -/
namespace Pinwheel.Collective.Colors

open Retry

variable {n k m : Nat} {f g : Map k} {x y : SetOf n} {u v : List Bool}

def costUnit (k : Nat) := 2*(k-1)*k

theorem upward (hk : 3 ≤ k) (g : Map k) : Choose (costUnit k) id g :=
  ((closed hk).route (neighbors hk) g).1

theorem onto (hk : 3 ≤ k) (h : Function.Injective f) : Function.Surjective f := by
  obtain ⟨u,_,_,_,p,_⟩ := plain hk f id
  intro y
  obtain ⟨q,lt,eq⟩ := (p.returns h).onto y.isLt
  exact ⟨⟨q,lt⟩,Fin.ext ((p ⟨q,lt⟩).1.symm.trans eq)⟩

theorem inverse (hk : 3 ≤ k) (h : Function.Injective f) :
    ∃ g : Map k, Function.Injective g ∧ g ∘ f = id ∧ f ∘ g = id := by
  letI : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  obtain ⟨g,p⟩ := h.exists_leftInverse
  have right : Function.LeftInverse f g := by
    intro y
    obtain ⟨x,rfl⟩ := onto hk h y
    exact congrArg f (p x)
  exact ⟨g,right.injective,funext p,funext right⟩

theorem pair (hk : 3 ≤ k) (p : Function.Injective f) (q : Function.Injective g)
    (z : Map k) (r : Function.Injective z) :
    ∃ a b : Map k, Function.Injective a ∧ Function.Injective b ∧
      a ∘ f = g ∧ a ∘ b = z := by
  obtain ⟨i,t,li,_⟩ := inverse hk p
  let a := g ∘ i
  have ha := q.comp t
  obtain ⟨j,hj,_,rj⟩ := inverse hk ha
  refine ⟨a,j ∘ z,ha,hj.comp r,?_,?_⟩
  · rw [show a ∘ f = g ∘ (i ∘ f) by rfl,li,Function.comp_id]
  rw [show a ∘ (j ∘ z) = ((g ∘ i) ∘ j) ∘ z by rfl,rj,Function.id_comp]

def moving (goal : SetOf n → Map k) (xs : List (SetOf n)) :=
  ∃ (w : Word n) (p : SetOf n → Map k) (final : Map k), Function.Injective final ∧
    (∀ y, Function.Injective (p y) ∧
      Acts (costUnit k * (xs.length-1)) (p y) (read w y)) ∧
    (∀ y ∈ xs, final ∘ p y = goal y)

theorem start (goal : SetOf n → Map k) (ok : ∀ y, Function.Injective (goal y)) (x) :
    moving goal [x] := by
  refine ⟨[],fun _ => id,goal x,ok x,fun y => ⟨Function.injective_id,?_⟩,?_⟩
  · simp [Acts,read,run,cost]
  simp

theorem extend (hk : 3 ≤ k) {goal : SetOf n → Map k}
    (ok : ∀ y, Function.Injective (goal y)) {xs : List (SetOf n)}
    (ne : xs ≠ []) (less : ∀ y ∈ xs, More x y)
    (before : moving goal xs) : moving goal (x::xs) := by
  obtain ⟨w,p,z,hz,all,old⟩ := before
  obtain ⟨a,b,ha,hb,first,change⟩ := pair hk (all x).1 (ok x) z hz
  obtain ⟨u,v,le,lo,hi⟩ := upward hk b
  let q := fun y => if outside x y then b ∘ p y else p y
  refine ⟨w ++ pick (gate x) u v,q,a,ha,?_,?_⟩
  · intro y
    rw [seq,selected le]
    have add : (x::xs).length-1 = xs.length-1+1 := by
      cases xs <;> simp_all
    rw [add,Nat.mul_succ]
    cases h : outside x y
    · simpa [gate,h,q] using And.intro (all y).1 ((all y).2.seq lo)
    simpa [gate,h,q] using And.intro (hb.comp (all y).1) ((all y).2.seq hi)
  intro y m
  rcases List.mem_cons.mp m with rfl | laterRow
  · simpa [q,atRow] using first
  have test := catches.mpr (less y laterRow)
  simp only [q,test,if_true]
  rw [show a ∘ (b ∘ p y) = (a ∘ b) ∘ p y by rfl,change,old y laterRow]

theorem stage (hk : 3 ≤ k) {goal : SetOf n → Map k}
    (ok : ∀ y, Function.Injective (goal y)) {xs : List (SetOf n)}
    (ne : xs ≠ []) (sort : xs.Pairwise More) : moving goal xs := by
  induction xs
  · contradiction
  rename_i x xs ih
  by_cases emp : xs = []
  · subst xs
    exact start goal ok x
  obtain ⟨next,sub⟩ := List.pairwise_cons.mp sort
  exact extend hk ok emp next (ih emp sub)

theorem route (hk : 3 ≤ k) {goal : SetOf n → Map k}
    (ok : ∀ y, Function.Injective (goal y)) :
    ∃ w : Word n, ∀ y, Acts (costUnit k * 2^n) (goal y) (read w y) := by
  have positive : 0 < 2^n := Nat.pow_pos (by decide)
  have ne : rows n ≠ [] := by
    intro eq
    have := size n
    rw [eq,List.length_nil] at this
    omega
  obtain ⟨w,p,z,_,all,done⟩ := stage hk ok ne (order n)
  obtain ⟨_,v,_,_,last⟩ := upward hk z
  refine ⟨w ++ fixed _ v,fun y => ?_⟩
  rw [seq,fixed_read,← done y (enumerate y)]
  have step := (all y).2.seq last
  rw [size,← Nat.mul_succ,show ((2:Nat)^n-1).succ = 2^n by omega] at step
  exact step

end Pinwheel.Collective.Colors
