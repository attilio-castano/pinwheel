import Pinwheel.Collective.ArithmeticCommuting

/-! Which aggregate bills can carry a phase? A residue constraint
is exact. The phase either follows from the totals or is entirely free. -/
namespace Pinwheel.Collective.Arithmetic

open Feedback
open Feedback.Weight (charge)

variable {n : Nat} {x y : Colors.SetOf n} {u v w : List Bool}
variable {i j q : Digit} {a b c f g : Motion} {h z r s : Int}
variable {k l : Nat} {d e : Bool → Int} {t : Bool}

def Represents (g : Motion) (i : Digit) (d : Bool → Int) (a : Motion) :=
  Commutes g a ∧ a.dest 0 = orbit g 0 i ∧ a.fee.sum = d

def Compatible (g : Motion) (i : Digit) (d : Bool → Int) :=
  ∀ t, d t % 5 = ((i.val : Int) * g.fee.sum t) % 5

def Split (g : Motion) := ∀ t, g.fee.sum t % 5 = 0

def Faithful (g : Motion) :=
  ∀ a b, Commutes g a → Commutes g b → a.fee.sum = b.fee.sum → a = b

theorem recorded (h : Cycle g) (p : Commutes g a) :
    ∃ i, Represents g i a.fee.sum a := by
  obtain ⟨k,d,rfl⟩ := (normal h).mp p
  exact ⟨k,p,rfl,rfl⟩

theorem Represents.formula (h : Cycle g) (rep : Represents g i d a) :
    ∃ c, a = form g i.val c := by
  obtain ⟨j,e,rfl⟩ := (normal h).mp rep.1
  have same : j = i := full (h 0) rep.2.1
  exact ⟨e,by rw [same]⟩

theorem Represents.only (h : Cycle g) (p : Represents g i d a) (q : Represents g i d b) :
    a = b := by
  obtain ⟨c,rfl⟩ := p.formula h
  obtain ⟨e,rfl⟩ := q.formula h
  apply congrArg (form g i.val)
  funext t
  have eq := congrFun (p.2.2.trans q.2.2.symm) t
  rw [form_sum h,form_sum h] at eq
  omega

theorem Represents.fits (h : Cycle g) (p : Represents g i d a) : Compatible g i d := by
  obtain ⟨c,rfl⟩ := p.formula h
  intro t
  rw [← p.2.2,form_sum h]
  omega

theorem realizes (h : Cycle g) : (∃ a, Represents g i d a) ↔ Compatible g i d := by
  constructor
  · rintro ⟨a,p⟩
    exact p.fits h
  intro fit
  let c := fun t => (d t - (i.val : Int) * g.fee.sum t) / 5
  refine ⟨form g i.val c,form_com _ _ _,rfl,?_⟩
  funext t
  rw [form_sum h]
  have ok := fit t
  unfold c
  omega

theorem Represents.add (h : Cycle g) (p : Represents g i d a) (q : Represents g j e b) :
    Represents g (i+j) (fun t => d t + e t) (follow a b) := by
  refine ⟨p.1.seq q.1,?_,?_⟩
  · obtain ⟨c,rfl⟩ := p.formula h
    obtain ⟨r,rfl⟩ := q.formula h
    rw [carryFee h]
    rfl
  funext t
  simp only [follow,Fee.sum_add,Five.through (h.oneOrbit p.1),p.2.2,q.2.2]

theorem Split.free (h : Split g) (i : Digit) (d : Bool → Int) :
    Compatible g i d ↔ ∀ t, d t % 5 = 0 := by
  unfold Compatible
  simp [Int.mul_emod _ (g.fee.sum _) 5,h _]

theorem Split.ambiguous (h : Cycle g) (s : Split g) : ¬ Faithful g := by
  intro faith
  have all (i : Digit) := (realizes (i := i) (d := fun _ => 0) h).mpr
    ((s.free i _).mpr (by decide))
  obtain ⟨a,p⟩ := all 0
  obtain ⟨b,q⟩ := all 1
  have eq := faith a b p.1 q.1 (p.2.2.trans q.2.2.symm)
  have same : orbit g 0 0 = orbit g 0 1 := p.2.1.symm.trans
    ((congrArg (fun m => m.dest 0) eq).trans q.2.1)
  have := full (h 0) same
  contradiction

theorem cancel (nz : z % 5 ≠ 0)
    (eq : ((i.val : Int) * z) % 5 = ((j.val : Int) * z) % 5) : i = j := by
  rw [Int.mul_emod,Int.mul_emod (j.val : Int)] at eq
  have poss : z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
  apply Fin.ext
  rcases poss with e|e|e|e <;> rw [e] at eq <;> omega

theorem determined (h : Cycle g) : Faithful g ↔ ¬ Split g := by
  refine ⟨fun p s => s.ambiguous h p,?_⟩
  intro no a b ha hb eq
  obtain ⟨i,p⟩ := recorded h ha
  obtain ⟨j,q⟩ := recorded h hb
  rw [eq] at p
  have same : i = j := by
    apply Classical.byContradiction
    intro ne
    apply no
    intro t
    exact Classical.byContradiction (fun nz =>
      ne (cancel nz (((p.fits h) t).symm.trans ((q.fits h) t))))
  subst j
  exact p.only h q

end Pinwheel.Collective.Arithmetic
