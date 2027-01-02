import Pinwheel.Collective.PassiveHistory

/-! A first-match list is the special case of a single positive hit.
All tests allowed here are arbitrary signed conjunctions. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}

def chain (v : A) : Rules p q A → Tree p q A
  | [] => .stop v
  | (u,a)::ts => .ask u (.stop a) (chain v ts)

variable {ts : Rules p q A}

theorem chain.runs (v : A) (ts : Rules p q A) (z : Panel p q) :
    (chain v ts).runs z (listen v ts z) ts.length 1 := by
  induction ts
  · rfl
  rename_i head ts ih
  obtain ⟨u,a⟩ := head
  by_cases on : u z <;> simp [chain,listen,Tree.runs,on,ih]

theorem chain.legal (v : A) (tests : ∀ t ∈ ts, High t.1) : (chain v ts).legal High := by
  induction ts
  · trivial
  rename_i head ts ih
  obtain ⟨u,a⟩ := head
  exact ⟨tests _ List.mem_cons_self,trivial,ih fun t h => tests t (List.mem_cons_of_mem _ h)⟩

theorem direct (tests : ∀ t ∈ ts, High t.1) (varies : Changes f)
    (ok : ∀ z, listen v ts z = f z) : (q+1)^p-1 ≤ ts.length := by
  have bound := history (t := ts.length) (k := 1) varies (chain.legal v tests)
    (fun z => by rw [← ok]; exact chain.runs v ts z)
  rw [histories.one] at bound
  omega

end Pinwheel.Collective.Passive
