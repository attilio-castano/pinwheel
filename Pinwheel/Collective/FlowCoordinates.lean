import Pinwheel.Collective.FlowEliminate
import Pinwheel.Collective.FlowScratch
import Pinwheel.Collective.ColorsRows

/-! Compile a change of coordinates, its inverse and an edit supported
on the zero word and the unit vector at i. Each costs one instruction. -/
namespace Pinwheel.Collective.Flow.InPlace

open Logic Colors

variable {n : Nat} {a b x y : SetOf n} {i j : Fin n} {m : Bool}

/-- A four-bit table ordered by the incoming bit plus twice the vote. -/
def bits (p q r s : Bool) : Table :=
  ⟨p.toNat + 2*q.toNat + 4*r.toNat + 8*s.toNat,by
    cases p <;> cases q <;> cases r <;> cases s <;> decide⟩

def ofTest (f : Bool → Bool → Bool) :=
  bits (f false false) (f true false) (f false true) (f true true)

def update (s : SetOf n) (op : Fin n → Bool → Bool → Bool) : Update (Fin n) :=
  ⟨false,fun j => ofTest (op j),s⟩

def tick := assign (α:=Fin n) false (List.finRange n)

def pivot (i : Fin n) := fun j => j == i
def others (i : Fin n) := fun j => j != i

def differences (a b : SetOf n) (i j : Fin n) := j != i && (a j ^^ b j)

def encode (a b : SetOf n) (i : Fin n) :=
  update (pivot i) fun j d c => (d ^^ a j) ^^ (differences a b i j && (c ^^ a i))

def decode (a b : SetOf n) (i : Fin n) :=
  update (pivot i) fun j d c => (d ^^ a j) ^^ (differences a b i j && c)

def center (i : Fin n) (m : Bool) :=
  update (others i) fun j d c => if j == i && !c then m || !d else d

theorem tab (f : Bool → Bool → Bool) (d c : Bool) :
    Logic.eval (ofTest f) d c = f d c := by
  unfold ofTest
  cases d <;> cases c <;> generalize f false false = p <;> generalize f true false = q <;>
    generalize f false true = r <;> generalize f true true = s
  all_goals cases p <;> cases q <;> cases r <;> cases s <;> decide +kernel

theorem read (s : SetOf n) (op : Fin n → Bool → Bool → Bool) :
    tick x (update s op) j = op j (x j) ((List.finRange n).any fun i => x i && s i) := by
  simp [tick,assign,update,tab,trigger]

theorem selected :
    ((List.finRange n).any fun j => x j && pivot i j) = x i := by
  apply Bool.eq_iff_iff.mpr
  simp [pivot]


theorem forward :
    tick x (encode a b i) j =
      ((x j ^^ a j) ^^ (differences a b i j && (x i ^^ a i))) := by
  rw [encode,read,selected]

theorem backward :
    tick x (decode a b i) j = ((x j ^^ a j) ^^ (differences a b i j && x i)) := by
  rw [decode,read,selected]

theorem cancel : tick (tick x (encode a b i)) (decode a b i) = x := by
  funext j
  rw [backward,forward,forward]
  simp [differences]
  generalize (j != i) = d
  cases d <;> cases x j <;> cases a j <;> cases b j <;> cases x i <;> cases a i <;> rfl

theorem to_zero : tick a (encode a b i) = fun _ => false := by
  funext j
  simp [forward]

theorem to_unit (e : a i ≠ b i) : tick b (encode a b i) = pivot i := by
  funext j
  rw [forward]
  have k : (b i ^^ a i) = true := by grind
  rw [k]
  by_cases t : j = i
  · subst j; simp [differences,pivot,k]
  have h : (j == i) = false := beq_eq_false_iff_ne.mpr t
  unfold differences pivot
  rw [bne,h]
  cases a j <;> cases b j <;> rfl

end Pinwheel.Collective.Flow.InPlace
