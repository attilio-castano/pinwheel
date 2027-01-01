import Pinwheel.Collective.DispatchSingleton

/-! Send the name first, then just that vehicle's scores. No other score is needed. -/
namespace Pinwheel.Collective.Dispatch

open Conversation (Tree frame decode cost bit)

variable {n s k b : Nat} {x y : Matrix n s} {v : Fin n} {d : Nat → Price s}

def report (k s : Nat) (z : Admit.Message (s*(k+1))) (a : Request n s) :=
  let y : Matrix n s := pad (fun _ => (profile k s).get (unpack z))
  staffed y (sole a.1) (fun j => some (a.2 j)) k

def answer (k s : Nat) (v : Fin n) : Protocol n s :=
  frame (s*(k+1)) (fun j => .inr fun x =>
    Admit.words _ ((profile k s).put (crop (k+1) x v)) j)
    (fun z => .finish (report k s z))

def question (b k s : Nat) : Protocol (2^b) s :=
  frame b (fun i => .inl fun a => Admit.words b a.1 i) (fun z => answer k s (unpack z))

theorem private_row (e : ∀ j ≤ k, x v j = y v j) :
    staffed x (sole v) (fun j => some (d j)) k = staffed y (sole v) (fun j => some (d j)) k := by
  rw [active (r:=d k) rfl,active (x:=y) (r:=d k) rfl,e k (Nat.le_refl _)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,reached]
  exact and_congr (forall_congr' fun j => forall_congr' fun h => by rw [e j (by omega)]) Iff.rfl

theorem answer_ok (a : Request n s) : (answer k s a.1).read x a =
    staffed x (sole a.1) (fun t => some (a.2 t)) k := by
  rw [answer,decode]
  simp only [bit,Sum.elim_inr,Tree.read,report,roundTrip,Codes.get_put]
  apply private_row
  intro j e
  simp [pad,crop,show j < k+1 by omega]

theorem solves : Exact (question b k s) k := by
  intro x a
  rw [question,decode]
  simp only [bit,Sum.elim_inl,roundTrip]
  exact answer_ok _

theorem answer_length : (answer k s v).depth = s*(k+1) := by
  rw [answer, cost (d:=0) _ _ (fun _ => rfl),Nat.add_zero]

theorem question_depth : (question b k s).depth = b+s*(k+1) := by
  rw [question]
  apply cost
  exact fun _ => answer_length

theorem optimum (p : 0 < s) (T : Protocol (2^b) s) (e : Exact T k) :
    (question b k s).depth ≤ T.depth := by
  rw [question_depth]
  exact serial p e

end Pinwheel.Collective.Dispatch
