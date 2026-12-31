import Pinwheel.Collective.PassiveSettle

/-! Compose adaptive test programs with additive bounds on tests
and hits. The chosen continuation may depend on the first answer. -/
namespace Pinwheel.Collective.Passive

open Classical Crossing
variable {p q n t k : Nat} {i j : Fin p} {a : Fin q}
variable {A : Type}
variable {c d : Pattern p q} {e : Face p q} {w : Switches p}
variable {u : Trial p q} {f : Panel p q → A} {v : A}
variable {P : Trial p q → Prop} {r : Tree p q A} {z : Panel p q}
variable {m n' : Nat} {B : Type}

def Tree.thenDo (g : A → Tree p q B) : Tree p q A → Tree p q B
  | .stop a => g a
  | .ask x yes no => .ask x (yes.thenDo g) (no.thenDo g)

def Solves (P : Trial p q → Prop) (f : Panel p q → A) (t k : Nat) :=
  ∃ r : Tree p q A, r.legal P ∧ ∀ z, r.runs z (f z) t k

variable {later : A → Tree p q B} {answer : B}

theorem Tree.runs.more (ok : r.runs z v t k) (time : t ≤ m) (hits : k ≤ n) :
    r.runs z v m n := by
  induction r generalizing t k m n
  · exact ok
  rename_i test y x ih jh
  cases t
  · exact False.elim ok
  cases m
  · omega
  rw [Tree.runs] at ok ⊢
  split at ok <;> rename_i h
  · rw [if_pos h]
    exact ⟨Nat.lt_of_lt_of_le ok.1 hits,ih ok.2 (by omega) (by omega)⟩
  rw [if_neg h]
  exact jh ok (by omega) hits

theorem Tree.thenDo.legal (ok : r.legal P) (every : ∀ a, (later a).legal P) :
    (r.thenDo later).legal P := by
  induction r
  · exact every _
  rename_i _ _ _ ih jh
  exact ⟨ok.1,ih ok.2.1,jh ok.2.2⟩

theorem Tree.runs.bind (ok : r.runs z v t k) (next : (later v).runs z answer m n) :
    (r.thenDo later).runs z answer (t+m) (k+n) := by
  induction r generalizing t k
  · rename_i a
    have eq : a = v := ok
    subst a
    exact next.more (Nat.le_add_left m t) (Nat.le_add_left n k)
  rename_i test y x ih jh
  cases t
  · exact False.elim ok
  rw [Tree.runs] at ok
  rw [thenDo,Nat.succ_add,Tree.runs]
  split at ok <;> rename_i h
  · rw [if_pos h]
    have := ok.1
    rw [show k+n-1 = k-1+n by omega]
    exact ⟨by omega,ih ok.2⟩
  rw [if_neg h]
  exact jh ok

theorem Solves.bind {g : A → Panel p q → B} (ok : Solves P f t k)
    (next : ∀ a, Solves P (g a) n m) :
    Solves P (fun z => g (f z) z) (t+n) (k+m) := by
  obtain ⟨first,legal,run⟩ := ok
  obtain ⟨last,after⟩ := axiomOfChoice next
  exact ⟨first.thenDo last,Tree.thenDo.legal legal fun a => (after a).1,
    fun z => (run z).bind ((after (f z)).2 z)⟩

theorem Solves.more (ok : Solves P f t k) (time : t ≤ n) (hits : k ≤ m) :
    Solves P f n m := by
  obtain ⟨r,legal,go⟩ := ok
  exact ⟨r,legal,fun z => (go z).more time hits⟩

theorem decideWith (yes no : Panel p q → A) (admit : P u)
    (hit : Solves P yes t k) (miss : Solves P no t (k+1)) :
    Solves P (fun z => if u z then yes z else no z) (t+1) (k+1) := by
  obtain ⟨y,left,go⟩ := hit
  obtain ⟨r,right,endRun⟩ := miss
  refine ⟨.ask u y r,⟨admit,left,right⟩,?_⟩
  intro z
  rw [Tree.runs]
  dsimp only
  by_cases on : u z
  · rw [if_pos on,if_pos on]
    exact ⟨Nat.zero_lt_succ _,go z⟩
  rw [if_neg on,if_neg on]
  exact endRun z

theorem Solves.fixed (P : Trial p q → Prop) (v : A) (t k : Nat) :
    Solves P (fun _ => v) t k := by
  exact ⟨.stop v,trivial,fun _ => rfl⟩

theorem Solves.map (ok : Solves P f t k) (translate : A → B) :
    Solves P (fun z => translate (f z)) t k := by
  exact ok.bind (g := fun a _ => translate a) (n := 0) (m := 0) fun _ => .fixed _ _ _ _

end Pinwheel.Collective.Passive
