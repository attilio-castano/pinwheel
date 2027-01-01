import Pinwheel.Collective.DispatchCensus

/-! When two jobs share an invitation, only an interior price at the second
job needs feedback unless the invitation names just one bidder. -/
namespace Pinwheel.Collective.Dispatch

variable {n s : Nat} {a : Pool n} {x : Matrix n s} {u : Nat → Price s}
  {r : Price s} {t : Fin (2^s-1)}

def edge (r : Price s) := 0 < r.val ∧ r.val < 2^s

def mid (r : Price s) (h : edge r) : Fin (2^s-1) := ⟨r.val-1,by unfold edge at h; omega⟩

def order (u : Nat → Price s) : Plan s := fun j => some (u j)

def briefPair (r : Price s) (t : Fin (2^s-1)) :=
  cat t r

theorem fits (s : Nat) : (2^s-1)*(2^s+1) ≤ 2^(s*2) := by
  rw [Nat.pow_mul, Nat.pow_two,Nat.mul_add,Nat.sub_mul]
  simp only [Nat.mul_one,Nat.one_mul]
  have := Nat.le_mul_of_pos_left (2^s) (Nat.two_pow_pos s)
  have p := Nat.two_pow_pos s
  omega

def packPair (r : Price s) (t : Fin (2^s-1)) : Admit.Message (s*2) :=
  Admit.words _ ((briefPair r t).castLE (fits s))

def pairPlan (r : Price s) (t : Fin (2^s-1)) : Plan s := fun j =>
  some (if j = 0 then r else (plusOne t).castSucc)

def parse (s : Nat) (z : Admit.Message (s*2)) : Plan s :=
  if h : (unpack z).val < (2^s-1)*(2^s+1) then
    let i := (⟨(unpack z).val,h⟩ : Fin ((2^s-1)*(2^s+1)))
    pairPlan (secondIndex (Nat.succ_pos _) i) (firstIndex (Nat.succ_pos _) i)
  else fun _ => none

theorem unpair : parse s (packPair r t) = pairPlan r t := by
  unfold parse packPair
  rw [roundTrip]
  erw [dif_pos (cat t r).isLt]
  simp only [Fin.val_castLE,Fin.eta,briefPair]
  rw [(indices _ _ _).1,(indices _ _ _).2]

theorem result (e : edge (u 1)) :
    staffed x a (parse s (packPair (u 0) (mid (u 1) e))) 1 = staffed x a (order u) 1 := by
  rw [unpair]
  apply agree
  intro j le
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · apply congrArg some
    apply Fin.ext
    simpa [pairPlan,plusOne,mid] using Nat.sub_add_cancel e.1
  rw [show j = 0 by omega]
  rfl

def single (a : Pool n) := ∃ i, a = sole i

def oneLeft (a : Pool n) := (List.finRange n).any a

instance : Decidable (edge r) := by unfold edge; infer_instance

def encode (u : Nat → Price s) : Admit.Message (s*2) :=
  if e : edge (u 1) then packPair (u 0) (mid (u 1) e) else fun _ => false

def resolve (a : Pool n) (u : Nat → Price s) (b : Bool) :=
  if edge (u 1) then b else decide ((u 1).val = 0) && oneLeft a

theorem survivor (h : ¬ single a) (d : Plan s) :
    oneLeft a = true ↔ ∃ i, before x a d 1 i = true := by
  simp only [oneLeft,List.any_eq_true,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,p⟩
    apply Classical.byContradiction
    intro gone
    have w (j : Fin n) (y : a j = true) : takes x 0 a (d 0) j = true := by
      rw [←Bool.not_eq_false]
      intro l
      exact gone ⟨j,by simp [before,keep,y,l]⟩
    apply h
    refine ⟨i,?_⟩
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [sole,beq_iff_eq]
    exact ⟨fun y => take_unique (w i p) (w j y),fun e => by rw [e,p]⟩
  rintro ⟨i,v⟩
  exact ⟨i,(persists.mp v).1⟩

theorem resolution (h : ¬ single a) :
    resolve a u (staffed x a (parse s (encode u)) 1) = staffed x a (order u) 1 := by
  by_cases t : edge (u 1)
  · simpa [resolve,encode,t] using (result (a:=a) (x:=x) t)
  rw [resolve,if_neg t]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq,survivor (x:=x) h (order u),staffing (r:=u 1) rfl]
  constructor
  · rintro ⟨e,i,z⟩
    exact ⟨i,z,by rw [e]; omega⟩
  rintro ⟨i,z,e⟩
  unfold edge at t
  have := (x i 1).isLt
  exact ⟨by omega,i,z⟩

end Pinwheel.Collective.Dispatch
