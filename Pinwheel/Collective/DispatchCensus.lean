import Pinwheel.Collective.DispatchQuote

/-! Split by whether the first member is invited. Carry enough names to run
the vacancy test in every branch. -/
namespace Pinwheel.Collective.Dispatch

variable {n m k s p q : Nat}

structure Selection (n m : Nat) where
  mask : Pool n
  name : Fin m → Fin n
  distinct : Function.Injective name
  yes : ∀ i, mask (name i) = true

def front (b : Bool) (x : Pool n) : Pool (n+1) := Fin.cases b x

variable {x y : Pool n} {b c : Bool}

theorem front_same (e : front b x = front c y) : b = c ∧ x = y := by
  constructor
  · simpa [front] using congrFun e 0
  funext i
  simpa [front] using congrFun e i.succ

def skip (r : Selection n m) : Selection (n+1) m := by
  refine ⟨front false r.mask,fun i => (r.name i).succ,?_,?_⟩
  · exact fun _ _ e => r.distinct (Fin.succ_inj.mp e)
  intro i
  simp [front,r.yes]

def join (r : Selection n m) : Selection (n+1) (m+1) := by
  refine ⟨front true r.mask,Fin.cases 0 (fun i => (r.name i).succ),?_,?_⟩
  · intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp at e ⊢
    · exact False.elim (Fin.succ_ne_zero _ e.symm)
    · exact False.elim (Fin.succ_ne_zero _ e)
    exact r.distinct e
  intro i
  cases i using Fin.cases <;> simp [front,r.yes]

structure Class (n m p : Nat) where
  get : Fin p → Selection n m
  diff : Function.Injective (fun i => (get i).mask)

def blend (u : Class n (m+1) p) (v : Class n m q) :=
  Fin.addCases (motive:=fun _ : Fin (p+q) => Selection (n+1) (m+1))
    (fun i => skip (u.get i)) (fun j => join (v.get j))

theorem separated (u : Class n (m+1) p) (v : Class n m q) :
    Function.Injective (fun i => (blend u v i).mask) := by
  intro i j e
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [blend,Fin.addCases_left,Fin.addCases_right,skip,join] at e
  · exact congrArg (Fin.castAdd q) (u.diff (front_same e).2)
  · exact Bool.noConfusion (front_same e).1
  · exact Bool.noConfusion (front_same e).1
  exact congrArg (Fin.natAdd p) (v.diff (front_same e).2)

def large : Nat → Nat → Nat
  | n,0 => 2^n
  | 0,_+1 => 0
  | n+1,m+1 => large n (m+1) + large n m

def allLarge : (n m : Nat) → Class n m (large n m)
  | n,0 => by
    rw [large]
    exact ⟨fun i => ⟨Admit.words n i,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩,
      Admit.words_inj n⟩
  | 0,_+1 => by
    rw [large]
    exact ⟨Fin.elim0,fun i => i.elim0⟩
  | n+1,m+1 => by
    rw [large]
    let u := allLarge n (m+1)
    let v := allLarge n m
    exact ⟨blend u v,separated u v⟩

def listAll (n k : Nat) (i : Fin (large n (k+1))) : Fleet n k :=
  let r := (allLarge n (k+1)).get i
  ⟨r.mask,r.name,r.distinct,r.yes⟩

theorem regular (n k : Nat) : Unique (listAll n k) := by
  exact (allLarge n (k+1)).diff

theorem population {T : Forum n s} (hs : 0 < s) (e : Answers T k) :
    large n (k+1)*(2^s-1)^(k+1) ≤ 2^T.depth := by
  exact Nat.le_trans (volume hs (regular n k) e) T.size

theorem boundary {T : Forum 6 2} (e : Answers T 1) : 10 ≤ T.depth := by
  have v : 513 ≤ 2^T.depth := by
    exact Nat.le_trans (by decide +kernel) (population (by decide) e)
  have t : 2^9 < 2^T.depth := Nat.lt_of_lt_of_le (by decide) v
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp t

end Pinwheel.Collective.Dispatch
