import Pinwheel.Collective.RetryChoice
import Pinwheel.Collective.ChoiceSequence

/-! An AND of transmitted levels gives a choice between arbitrary
maps. Logical "pass" is a low on the pin. -/
namespace Pinwheel.Collective.Retry

open Feedback (Below mask)
open Feedback.Choice (Question)

def invert (w : List Bool) := w.map (!·)

variable {k n : Nat} {u v : List Bool} {f g : Map k} {α : Type}

theorem dual (ord : Below u v) : Below (invert v) (invert u) := by
  induction u generalizing v
  · have := ord.1
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero this.symm
    exact Below.same _
  rename_i x u ih
  cases v
  · have := ord.1
    simp at this
  rename_i y v
  obtain ⟨bit,tail⟩ := ord.tails
  have common : (!x && !y) = !y := by cases x <;> cases y <;> simp_all
  obtain ⟨len,eq⟩ := ih tail
  change Below ((!y)::invert v) ((!x)::invert u)
  simp only [Below,mask,List.zipWith_cons_cons,List.cons.injEq,List.length_cons,Nat.succ.injEq] at len eq ⊢
  exact ⟨len,common,eq⟩

@[simp] theorem cancel (w : List Bool) : invert (invert w) = w := by
  simp [invert,Function.comp_def]

/-- The header, launch and tail are outside this block. -/
theorem select (ok : Choose n f g) (answer : α → Bool) :
    ∃ a : Question α, a.answer = answer ∧ a.low.length = 2*k*n ∧
      ∀ i others, Acts n (if answer i && others.all answer then f else g)
        (invert (Question.combine i others (Question.send [a]))) := by
  obtain ⟨l,h,p,x,y⟩ := ok
  let a : Question α := ⟨invert h,invert l,dual p,answer⟩
  refine ⟨a,rfl,?_,?_⟩
  · simp [a,invert,y.1]
  intro i others
  rw [Question.unanimous]
  change Acts n _ (invert (a.pick (answer i && others.all answer) ++ []))
  cases eq : answer i && others.all answer
  · simpa [Question.pick,a] using y
  simpa [Question.pick,a] using x

def steps (k : Nat) := 2*(k-1)*k
def plan (k : Nat) := 2*steps k + steps k
def bits (k : Nat) := 2*k*plan k
def load (k : Nat) := (2*k-2)*plan k

theorem program (hk : 3 ≤ k) (f g : Map k) (answer : α → Bool) :
    ∃ a : Question α, a.answer = answer ∧ a.low.length = bits k ∧
      ∀ i others, let w := raw k (invert (Question.combine i others (Question.send [a])))
                  w.length = k*bits k ∧
                  ∀ q : Fin k, act (k+1) 2 q.val w =
                    ((if answer i && others.all answer then f else g) q).val ∧
                    charge (k+1) q.val w = load k := by
  obtain ⟨a,same,len,ok⟩ := select (universal hk f g) answer
  refine ⟨a,same,len,?_⟩
  intro i others
  specialize ok i others
  refine ⟨?_,?_⟩
  · rw [span hk,ok.1]
    rfl
  intro q
  obtain ⟨x,y,_⟩ := simulate hk (Nat.le_of_lt q.isLt)
    (invert (Question.combine i others (Question.send [a])))
  rw [x,y]
  exact ok.2 q

theorem budgets :
    bits 5 = 1200 ∧ load 5 = 960 ∧ bits 17 ≤ 65535 ∧ load 17 + 1 ≤ 65535 ∧
    65535 < bits 18 := by
  decide

end Pinwheel.Collective.Retry
