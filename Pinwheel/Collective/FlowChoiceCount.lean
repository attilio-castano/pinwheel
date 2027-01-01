import Pinwheel.Collective.FlowChoiceBatch
import Pinwheel.Collective.AdmitCost

/-! Separate inputs using only local grants. Even arbitrary interaction
must give every case in a witness a different public transcript. -/
namespace Pinwheel.Collective.Flow.Choice

open Screen
variable {α β γ : Type} {a : Bool} {x x' : Mask α} {y y' : Mask β}
  {P : Rule α} {Q : Rule β} {m n : Nat} {extra : Bool}

structure Witness (P : Rule α) (n : Nat) where
  input : Fin n → Mask α
  live : ∀ j, P.jobs.any (input j) = true
  apart : ∀ ⦃j k⦄, Local P false (input j) (input k) → j = k

def one (P : Rule α) : Witness P 1 :=
  ⟨fun _ => everybody,fun _ => P.all,fun _ _ _ => Subsingleton.elim _ _⟩

def part (j : Fin (m*n)) : Fin m × Fin n :=
  have e : 0 < n := (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt j.isLt))
  (⟨j.val/n,(Nat.div_lt_iff_lt_mul e).mpr j.isLt⟩,⟨j.val%n,Nat.mod_lt _ e⟩)

theorem inject (r : Witness P n) {send : Mask α → γ}
    (h : Informs P extra send) : Function.Injective (send ∘ r.input) := by
  intro i j e
  exact r.apart ⟨(h e).1,by simp⟩

theorem Witness.lower (r : Witness P n) {b t : Nat}
    {send : Mask α → Fin b → Fin (t+1)}
    (h : Informs P extra send) : n ≤ (t+1)^b := by
  exact Rounds.bitCost _ (inject r h)

theorem Witness.binary (r : Witness P n) {b : Nat}
    {send : Mask α → Admit.Message b} (h : Informs P extra send) : n ≤ 2^b := by
  apply r.lower (send:=Admit.binary ∘ send) (extra:=extra)
  exact fun _ _ e => h (Admit.binary_inj e)

theorem part_inj : Function.Injective (@part m n) := by
  intro i j h
  have z := congrArg (fun p => n*p.1.val+p.2.val) h
  simpa [part,Nat.div_add_mod,Fin.ext_iff] using z

theorem together_split (h : Local (both P Q) false (Sum.elim x y) (Sum.elim x' y')) :
    Local P false x x' ∧ Local Q false y y' := by
  exact ⟨⟨fun i t => h.1 (.inl i) t,by simp⟩,⟨fun j t => h.1 (.inr j) t,by simp⟩⟩

def Witness.product (r : Witness P m) (s : Witness Q n) : Witness (both P Q) (m*n) := by
  refine ⟨fun i => Sum.elim (r.input (part i).1) (s.input (part i).2),?_,?_⟩
  · intro i; rw [both,active,r.live]; rfl
  intro i j e
  obtain ⟨a,b⟩ := together_split e
  exact part_inj (Prod.ext (r.apart a) (s.apart b))

theorem blocked (h : P.jobs.any x = true) (k : Q.jobs.any y = true) :
    ¬Local (prefer P Q) false (Sum.elim x everybody) (Sum.elim nobody y) := by
  intro d
  obtain ⟨j,z,w⟩ := Rule.win k
  have t := d.1 (.inr j) z.symm
  have c : P.jobs.any nobody = false := by simp [nobody]
  simp only [prefer,right,h,c,w] at t
  contradiction

theorem Local.flip (t : Local P extra x x') : Local P extra x' x := by
  exact ⟨fun i z => (t.1 i z.symm).symm,fun u => (t.2 u).symm⟩

def Witness.sum (r : Witness P m) (s : Witness Q n) : Witness (prefer P Q) (m+n) := by
  let f : Fin (m+n) → Mask (α ⊕ β) := Fin.addCases
    (fun i => Sum.elim (r.input i) everybody) (fun j => Sum.elim nobody (s.input j))
  refine ⟨f,?_,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp only [f,Fin.addCases_left,Fin.addCases_right,
    prefer,active,r.live,s.live,Bool.true_or,Bool.or_true]
  intro i j e
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [f,Fin.addCases_left,Fin.addCases_right] at e
  · exact congrArg _ (r.apart ⟨fun k t => e.1 (.inl k) t,by simp⟩)
  · exact False.elim (blocked (r.live _) (s.live _) e)
  · exact False.elim (blocked (r.live _) (s.live _) e.flip)
  exact congrArg _ (s.apart e.second)

end Pinwheel.Collective.Flow.Choice
