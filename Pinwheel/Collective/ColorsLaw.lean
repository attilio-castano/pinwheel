import Pinwheel.Collective.ColorsAdjust

/-! For reversible outputs there is exactly one obstruction. The totals
must agree up to translation with full turns in a legal flag program. -/
namespace Pinwheel.Collective.Colors

open Retry

variable {k n : Nat} {u : List Bool} {w : Word n}
variable {f : SetOf n → Map k} {p : SetOf n → Price k}

def Compiles (f : SetOf n → Map k) (p : SetOf n → Price k) :=
  ∃ w : Word n, ∃ b, ∀ x, Pays (read w x) b (f x) (p x)

def Counts (k : Nat) (a : SetOf n → Int) :=
  ∃ w : Word n, ∃ c : Int, ∀ x,
    Returns k (read w x) ∧ a x = c + (laps k 0 (read w x) : Int)

def action (h : Returns k u) : Map k :=
  fun q => ⟨run k q.val u,h.inside _ q.isLt⟩

def spend (k : Nat) (u : List Bool) : Price k :=
  fun q => cost k q.val u

theorem distinct (h : Returns k u) : Function.Injective (action h) := by
  intro i j eq
  exact Fin.ext (h.distinct _ _ i.isLt j.isLt (congrArg Fin.val eq))

theorem raw (h : Returns k u) : Pays u 0 (action h) (spend k u) := by
  intro i
  exact ⟨rfl,(Int.zero_add _).symm⟩

theorem sum (hk : 3 ≤ k) (h : Returns k u) :
    amount (spend k u) = ((k-1)*u.length : Nat) + (laps k 0 u : Int) := by
  have a := (raw h).totals
  rw [budget hk h,Int.natCast_add,Int.mul_zero,Int.zero_add] at a
  exact a.symm

theorem totals (hk : 3 ≤ k) (h : ∀ x, Function.Injective (f x))
    (prog : Compiles f p) : Counts k (amount ∘ p) := by
  obtain ⟨w,b,run⟩ := prog
  refine ⟨w,((k-1)*w.length : Nat) - (k : Int)*b,fun x => ?_⟩
  have ret := (run x).returns (h x)
  have a := (run x).totals
  rw [budget hk ret,width,Int.natCast_add] at a
  refine ⟨ret,?_⟩
  dsimp only [Function.comp_apply]
  omega

theorem correct (hk : 3 ≤ k) {a : SetOf n → Map k}
    (hf : ∀ x, Function.Injective (f x)) (ha : ∀ x, Function.Injective (a x)) :
    ∃ (t : Word n) (b : Int) (g : SetOf n → Map k),
      ∀ x, Pays (read t x) b (g x) free ∧ g x ∘ a x = f x := by
  obtain ⟨i,h⟩ := Classical.axiomOfChoice (fun x => inverse hk (ha x))
  let g := fun x => f x ∘ i x
  obtain ⟨t,all⟩ := route (goal := g) hk (fun x => (hf x).comp (h x).1)
  refine ⟨t,((2*k-2)*(costUnit k*2^n) : Nat),g,fun x => ⟨?_,?_⟩⟩
  · intro q
    exact ⟨((all x).2 q).1,by rw [((all x).2 q).2]; simp [free]⟩
  rw [show g x ∘ a x = f x ∘ (i x ∘ a x) by rfl,(h x).2.1,Function.comp_id]

theorem realize (hk : 3 ≤ k) (h : ∀ x, Function.Injective (f x))
    (available : Counts k (amount ∘ p)) : Compiles f p := by
  obtain ⟨w,c,ok⟩ := available
  let d := fun x i => p x i - spend k (read w x) i
  have eq : sameBill d (c-((k-1)*w.length : Nat)) := by
    intro x
    dsimp only [d]
    rw [amount_sub,sum hk (ok x).1,width]
    have a := (ok x).2
    dsimp at a
    omega
  obtain ⟨u,b,before⟩ := assign hk eq
  obtain ⟨t,r,g,after⟩ := correct hk h (fun x => distinct (ok x).1)
  refine ⟨u ++ w ++ t,b+0+r,fun x => ?_⟩
  rw [seq,seq]
  have all := ((before x).seq (raw (ok x).1)).seq (after x).1
  rw [Function.comp_id,(after x).2] at all
  simpa [d,free] using all

theorem law (hk : 3 ≤ k) (h : ∀ x, Function.Injective (f x)) :
    Compiles f p ↔ Counts k (amount ∘ p) := by
  exact ⟨totals hk h,realize hk h⟩

end Pinwheel.Collective.Colors
