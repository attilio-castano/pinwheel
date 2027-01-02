import Pinwheel.Collective.FlowMeet
import Pinwheel.Collective.DispatchFixed

/-! Price just feasibility with a fixed message. An address must isolate a
winner. The invitation can include other participants. -/
namespace Pinwheel.Collective.Flow.Meeting

open Screen (Mask nobody everybody seen)
open Library

variable {ι α : Type} {p d b : Nat} {P : Choice.Rule ι}
  {name : ι → Fin p} {fields : α → List (Field ι)}
  {i : Fin p} {j : Fin d} {a : α}

abbrev Matrix (p d : Nat) := Fin p → Fin d → Bool

variable {board : Matrix p d}

def calendarOf (name : ι → Fin p) (board : Matrix p d) (openAt : Fin d → Bool) :=
  (List.finRange d).map fun j => Silence.Date.mk (openAt j) (fun i => board (name i) j) everybody

def response (P : Choice.Rule ι) (name : ι → Fin p)
    (fields : α → List (Field ι)) (board : Matrix p d) (a : α) (openAt : Fin d → Bool) :=
  success P everybody (fields a) (calendarOf name board openAt)

def elected (P : Choice.Rule ι) (fields : α → List (Field ι)) (a : α) :=
  P.select (invited (fields a) everybody)

def Only (P : Choice.Rule ι) (name : ι → Fin p) (fields : α → List (Field ι)) (a : α) (i : Fin p) :=
  (∃ j, elected P fields a j = true) ∧ ∀ j, elected P fields a j = true → name j = i

def Addresses (P : Choice.Rule ι) (name : ι → Fin p) (fields : α → List (Field ι)) :=
  ∀ i, ∃ a, Only P name fields a i

structure Fixed (P : Choice.Rule ι) (name : ι → Fin p)
    (fields : α → List (Field ι)) (d b : Nat) where
  write : Matrix p d → Admit.Message b
  read : α → (Fin d → Bool) → Admit.Message b → Bool
  exact : ∀ board a u, read a u (write board) = response P name fields board a u

theorem active (k : Only P name fields a i) :
    seen P.jobs (elected P fields a) (fun h => board (name h) j) = board i j := by
  apply Bool.eq_iff_iff.mpr
  rw [Screen.seen_iff]
  constructor
  · rintro ⟨u,_,t,h⟩
    rwa [k.2 u t] at h
  obtain ⟨u,h⟩ := k.1
  exact fun z => ⟨u,P.full u,h,by rw [k.2 u h]; exact z⟩

theorem access (k : Only P name fields a i) (j : Fin d) :
    response P name fields board a (fun t => t == j) = !board i j := by
  apply Bool.eq_iff_iff.mpr
  simp [response,success,calendarOf,Silence.feasible,Silence.accepts]
  exact active k

theorem Fixed.inject (m : Fixed P name fields d b) (c : Addresses P name fields) :
    Function.Injective m.write := by
  intro x y h
  funext i j
  obtain ⟨u,r⟩ := c i
  suffices e : (!x i j) = !y i j from by simpa using e
  rw [←access r,←access r,←m.exact,←m.exact,h]

def bytes (x : Matrix p d) : Dispatch.Data p d 1 :=
  fun i => Admit.binary (x i)

def bits (u : Dispatch.Data p d 1) : Matrix p d :=
  fun i j => u i j == 1

def pack (x : Matrix p d) :=
  Admit.words _ ((Dispatch.store p 1 d).put (bytes x))

def unpack (p d : Nat) (w : Admit.Message (1*d*p)) :=
  bits ((Dispatch.store p 1 d).get (Dispatch.unpack w))

theorem saved : bits (bytes board) = board := by
  funext i j
  cases e : board i j <;> simp [bits,bytes,Admit.binary,e]

theorem inverse {u : Dispatch.Data p d 1} : bytes (bits u) = u := by
  funext i j
  apply Admit.test_digit
  simp only [bytes,bits,Admit.binary]
  have h (z : Bool) : ((⟨z.toNat,Bool.toNat_lt _⟩ : Fin 2) == 1) = z := by cases z <;> rfl
  exact h _

theorem pack_ok : unpack p d (pack board) = board := by
  rw [unpack,pack,Dispatch.roundTrip,Dispatch.Codes.get_put,saved]

def sendAll (P : Choice.Rule ι) (name : ι → Fin p) (fields : α → List (Field ι)) (d : Nat) :
    Fixed P name fields d (p*d) := by
  rw [show p*d = 1*d*p by simp [Nat.mul_comm]]
  exact ⟨pack,fun a u m => response P name fields (unpack _ _ m) a u,fun _ _ _ => by rw [pack_ok]⟩

theorem Fixed.cost (m : Fixed P name fields d b) (c : Addresses P name fields) : p*d ≤ b := by
  let z := Dispatch.store p 1 d
  have cap : 2^(1*d*p) ≤ 2^b := by
    apply Rounds.bitCost (p:=1) (fun i => Admit.binary (m.write (bits (z.get i))))
    intro u v e
    have h := congrArg bytes (m.inject c (Admit.binary_inj e))
    rw [inverse,inverse] at h
    exact (z.put_get u).symm.trans ((congrArg z.put h).trans (z.put_get v))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa [Nat.mul_comm] using cap

theorem batch (c : Addresses P name fields)
    (jobs : Matrix p d → Admit.Message b) (enable : α → (Fin d → Bool) → Admit.Message b)
    (decode : α → (Fin d → Bool) → Admit.Message b → Bool)
    (ok : ∀ x a u, decode a u (fun i => jobs x i || enable a u i) = response P name fields x a u) :
    p*d ≤ b := by
  exact Fixed.cost ⟨jobs,fun a u m => decode a u (fun i => m i || enable a u i),ok⟩ c

end Pinwheel.Collective.Flow.Meeting
