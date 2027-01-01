import Pinwheel.Collective.DispatchInterior

/-! After the first frame, change direction for a singleton. Otherwise only the
interior of the second price interval needs a decision from the fleet. -/
namespace Pinwheel.Collective.Dispatch

open Conversation (Tree frame bit decode cost first choose Sender)

variable {n s k d : Nat} {x : Matrix n s} {v : Fin n}
  {a : Pool n} {u : Choice n s}

def samePool (a : Pool n) (i : Fin n) :=
  (List.finRange n).all (fun j => a j == sole i j)

def which (a : Pool n) := (List.finRange n).find? (samePool a)

def returnRow (s : Nat) (v : Fin n) : Forum n s :=
  frame (s*2) (fun j => .inr fun x => Admit.words _ ((profile 1 s).put (crop 2 x v)) j)
    (fun z => .finish fun u => report 1 s z (v,u.2))

def returnTest (s : Nat) (a : Pool n) (z : Admit.Message (s*2)) : Forum n s :=
  .reply (fun x => staffed x a (parse s z) 1)
    (.finish fun u => resolve a u.2 false) (.finish fun u => resolve a u.2 true)

def questionPair (s : Nat) (a : Pool n) : Forum n s :=
  frame (s*2) (fun j => .inl fun u => encode u.2 j) (returnTest s a)

def proceed (s : Nat) (a : Pool n) : Forum n s :=
  match which a with
  | some v => returnRow s v
  | none => questionPair s a

def two (n s : Nat) : Forum n s :=
  frame n (fun j => .inl fun u => u.1 j) (proceed s)

theorem named (e : which a = some v) : a = sole v := by
  funext i
  have p : samePool a v = true := List.find?_some e
  simpa using List.all_eq_true.mp p i (List.mem_finRange i)

theorem unnamed (e : which a = none) : ¬ single a := by
  rintro ⟨j,h⟩
  apply List.find?_eq_none.mp e j (List.mem_finRange _)
  simp [samePool,h]

theorem personal : (returnRow s v).read x u = staffed x (sole v) (order u.2) 1 := by
  have t := answer_ok (x:=x) (k:=1) (v,u.2)
  rw [answer,decode] at t
  rw [returnRow,decode]
  exact t

theorem tested (z : Admit.Message (s*2)) :
    (returnTest s a z).read x u = resolve a u.2 (staffed x a (parse s z) 1) := by
  cases e : staffed x a (parse s z) 1 <;> simp [returnTest,Tree.read,e]

theorem dual : Answers (two n s) 1 := by
  intro x u
  rw [two,decode]
  change (proceed s u.1).read x u = _
  unfold proceed
  cases e : which u.1
  · rw [questionPair,decode,tested]
    exact resolution (unnamed e)
  rw [personal,named e]
  rfl

theorem limit_frame {A B : Type} (p : Fin k → Sender A B) (g : (Fin k → Bool) → Tree A B)
    (h : ∀ i, (g i).depth ≤ d) : (frame k p g).depth ≤ k+d := by
  induction k
  · simpa [frame] using h Fin.elim0
  rename_i k ih
  let child := fun b => frame k (fun i => p i.succ) (fun z => g (first b z))
  have m (b : Bool) : (child b).depth ≤ k+d := ih _ _ (fun _ => h _)
  have l := m false
  have r := m true
  rw [frame]
  change (choose (p 0) (child false) (child true)).depth ≤ _
  cases p 0 <;> simp only [choose,Sum.elim_inl,Sum.elim_inr,Tree.depth] <;> omega

theorem length_two : (two n s).depth ≤ n+s*2+1 := by
  rw [two,Nat.add_assoc]
  apply limit_frame
  intro a
  unfold proceed
  cases which a
  · rw [questionPair]
    apply limit_frame
    exact fun _ => Nat.le_refl _
  rename_i v
  change (returnRow s v).depth ≤ _
  rw [returnRow,cost (d:=0) _ _ (fun _ => rfl)]
  omega

end Pinwheel.Collective.Dispatch
