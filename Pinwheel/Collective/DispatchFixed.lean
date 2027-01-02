import Pinwheel.Collective.DispatchQueue

/-! Price in bits of an arbitrary fixed score message. The decoder has the entire job side. -/
namespace Pinwheel.Collective.Dispatch

variable {n s j k t m b L : Nat} {v : Fin n} {x y : Matrix n s} {a : Pool n}
  {r : Price s} {d : Plan s} {u w : Word} {f : Test}

open Compatibility (digits)
open Compatibility.Pair (rank digits_rank rank_digits)

structure Fixed (n s : Nat) (f : Test) (b : Nat) where
  write : Matrix n s → Admit.Message b
  read : Fin n → Plan s → Admit.Message b → Bool
  exact : ∀ x v d, read v d (write x) = f (staffed x (sole v) d)

/-- A stronger encoder works on arbitrary invitations. -/
structure Universal (n s : Nat) (f : Test) (b : Nat) where
  write : Matrix n s → Admit.Message b
  read : Pool n → Plan s → Admit.Message b → Bool
  exact : ∀ x a d, read a d (write x) = f (staffed x a d)

def weaker (u : Universal n s f b) : Fixed n s f b :=
  ⟨u.write, fun i => u.read (sole i),fun x i => u.exact x (sole i)⟩

def batch (f : Test) (send : Matrix n s → Admit.Message b)
    (ask : Fin n → Plan s → Admit.Message b) (answer : Admit.Message b → Bool)
    (ok : ∀ x v d, answer (fun i => send x i || ask v d i) = f (staffed x (sole v) d)) :
    Fixed n s f b :=
  ⟨send, fun v d msg => answer (fun i => msg i || ask v d i),ok⟩

abbrev Data (n L s : Nat) := Fin n → Fin L → Fin (2^s)

def crop (L : Nat) (x : Matrix n s) : Data n L s := fun i j => x i j

def pad (p : Data n L s) : Matrix n s := fun i j =>
  if e : j < L then p i ⟨j,e⟩ else ⟨0,Nat.two_pow_pos s⟩

structure Codes (α : Type) (q : Nat) where
  put : α → Fin q
  get : Fin q → α
  put_get : ∀ i, put (get i) = i
  get_put : ∀ i, get (put i) = i

def bundle (k : Nat) : (q : Nat) → 0 < q → Codes (Fin k → Fin q) (q^k)
  | 0,h => False.elim (by omega)
  | q+1,_ => ⟨rank q k,digits q k,rank_digits,digits_rank⟩

def identity (q : Nat) : Codes (Fin q) q := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

variable {α : Type} {q : Nat}

def parallel (k : Nat) (c : Codes α (2^s)) : Codes (Fin k → α) (2^(s*k)) := by
  rw [Nat.pow_mul]
  let h := bundle k _ (Nat.two_pow_pos s)
  refine ⟨fun x => h.put (fun i => c.put (x i)),fun y i => c.get (h.get y i),?_,?_⟩
  · intro y
    simp only [c.put_get,h.put_get]
  · intro x
    simp only [h.get_put,c.get_put]

def store (n s L : Nat) : Codes (Data n L s) (2^(s*L*n)) :=
  parallel n (parallel L (identity (2^s)))

def unpack (m : Admit.Message b) : Fin (2^b) := rank 1 _ (Admit.binary m)

theorem roundTrip (i : Fin (2^b)) : unpack (Admit.words b i) = i := by
  rw [unpack]
  refine Eq.trans ?_ (rank_digits (r:=1) i)
  apply congrArg (rank 1 b)
  funext j
  apply Admit.test_digit
  simp only [Admit.binary,Admit.words]
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

def enough (n s : Nat) (p : Horizon f L) : Universal n s f (s*L*n) := by
  let c := store n s L
  refine ⟨fun x => Admit.words _ (c.put (crop L x)),
    fun a d msg => f (staffed (pad (c.get (unpack msg))) a d),?_⟩
  intro x a d
  rw [roundTrip,c.get_put]
  apply same p
  intro j e i
  simp [pad,e,crop]

theorem Fixed.recover (u : Fixed n s f b) (p : Last f L) (e : u.write x = u.write y) :
    crop L x = crop L y := by
  funext i j
  apply score p j.isLt
  intro d
  rw [←u.exact,←u.exact,e]

theorem capacity (write : Matrix n s → Admit.Message b)
    (recover : ∀ {x y}, write x = write y → crop L x = crop L y) : s*L*n ≤ b := by
  let c := store n s L
  have cap : 2^(s*L*n) ≤ 2^b := by
    apply Rounds.bitCost (p:=1) (fun i => Admit.binary (write (pad (c.get i))))
    intro i j e
    have q := recover (Admit.binary_inj e)
    have y (z : Data n L s) : crop L (pad z) = z := by
      funext v t
      simp [crop,pad]
    rw [y,y] at q
    exact (c.put_get i).symm.trans ((congrArg c.put q).trans (c.put_get j))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cap

theorem last_job (j : Nat) : Last (fun w => w j) (j+1) := by
  constructor
  · exact fun u w h => h j (by omega)
  right
  refine ⟨fun _ => false,?_⟩
  simp [replace]

/-- When only the last job matters, no prebookings are needed to make all
    earlier scores observable. -/
def limit (p : Offer s) : Price s := p.getD 0

def ordinary (d : Plan s) : Plan s := fun j => some (limit (d j))

theorem plain (r : Price s) : ordinary (probe j r (fun _ => false)) =
    probe j r (fun _ => false) := by
  funext i
  by_cases e : i = j <;> simp [ordinary,limit,probe,e,force]

theorem cross (r : Price s) : ordinary (delayed j k r (fun _ => false)) =
    delayed j k r (fun _ => false) := by
  funext i
  unfold ordinary delayed
  split
  · rfl
  split <;> rfl

theorem alone (lt : j ≤ k)
    (e : ∀ d, staffed x (sole v) (ordinary d) k = staffed y (sole v) (ordinary d) k) :
    x v j = y v j := by
  have same (r : Price s) : compare x v j r = compare y v j r := by
    rcases Nat.eq_or_lt_of_le lt with rfl|h
    · have p := e (probe j r (fun _ => false))
      rw [plain,direct,direct] at p
      simpa [replace] using p
    · have p := e (delayed j k r (fun _ => false))
      rw [cross,contingent h,contingent h] at p
      simpa using p
  have i := same (x v j).castSucc
  have z := same (y v j).castSucc
  simp [compare] at i z
  exact Fin.ext (by omega)

theorem Fixed.lower (u : Fixed n s f b) (p : Last f L) : s*L*n ≤ b := by
  exact capacity u.write (fun {_ _} => u.recover p)

theorem vacancy (send : Matrix n s → Admit.Message b)
    (read : Fin n → (Nat → Price s) → Admit.Message b → Bool)
    (ok : ∀ x v d, read v d (send x) = staffed x (sole v) (fun j => some (d j)) k) :
    s*(k+1)*n ≤ b := by
  apply capacity send
  intro x y q
  funext v i
  apply alone (k:=k) (Nat.le_of_lt_succ i.isLt)
  intro d
  unfold ordinary
  rw [←ok,←ok,q]

end Pinwheel.Collective.Dispatch
