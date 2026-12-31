import Pinwheel.Collective.PassiveSpace

/-! A first match has to cover a fresh restriction even when its
answer can be decoded arbitrarily. The default is free. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}

abbrev Rules (p q : Nat) (A : Type) := List (Trial p q × A)

noncomputable def listen (d : A) : Rules p q A → Panel p q → A
  | [], _ => d
  | (u,a)::rest, x => if u x then a else listen d rest x

variable {l : Rules p q A}

theorem first (i : Fin p) (sensitive : Changes f) (e : Face p q)
    (correct : ∀ w, listen v l (fill e w) = f (fill e w)) :
    ∃ t ∈ l, Critical t.1 e := by
  induction l
  · have wrong := (correct (fun _ => True)).symm.trans (correct (flip (fun _ => True) i))
    exact False.elim (sensitive _ _ i wrong)
  rename_i rule rest ih
  obtain ⟨u,b⟩ := rule
  by_cases seen : ∃ w, u (fill e w)
  · obtain ⟨w,hit⟩ := seen
    refine ⟨(u,b),List.mem_cons_self, w,hit,?_⟩
    intro j on
    apply sensitive e w j
    rw [←correct,←correct,listen,listen,if_pos hit,if_pos on]
  obtain ⟨rule,mem,cut⟩ := ih (fun w => by simpa [listen,not_exists.mp seen w] using correct w)
  exact ⟨rule,List.mem_cons_of_mem _ mem,cut⟩

theorem budget (ok : ∀ t ∈ l, Small t.1) :
    Few (fun e => ∃ t ∈ l, Critical t.1 e) (l.length*(2^q)^p) := by
  induction l
  · exact ⟨[],Nat.zero_le _,by simp⟩
  rename_i t more ih
  rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
  apply ((ok t List.mem_cons_self).add (ih fun u mem => ok u (List.mem_cons_of_mem _ mem))).imp
  rintro e ⟨r,mem,yes⟩
  rcases List.mem_cons.mp mem with rfl|on
  · exact Or.inl yes
  exact Or.inr ⟨r,on,yes⟩

theorem length (three : 3 ≤ p) (pos : 0 < q) (h : ∀ t ∈ l, Allowed t.1)
    (sensitive : Changes f) (correct : ∀ z, listen v l z = f z) : q^p ≤ l.length := by
  apply cover
  apply (budget (l := l) (fun t mem => (h t mem).small three pos)).imp
  exact fun e _ => first ⟨0,by omega⟩ sensitive e (v := v) fun _ => correct _

end Pinwheel.Collective.Passive
