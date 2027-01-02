import Pinwheel.Collective.DrainRows

/-! Subtract whole cycles knowing just the two clocks. Continue
until a fixed rectangle suffices to decode the phase. -/
namespace Pinwheel.Collective.Feedback.Drain

namespace Curve

variable {p : Curve} {l r m n : Nat} (size : p.Small) (lo : 1 ≤ l) (hi : 1 ≤ r)

include size in
theorem interval (l r : Nat) :
    p.early ≤ p.offset l r ∧ p.offset l r ≤ p.later := by
  unfold Small at size
  unfold offset
  split <;> first | omega | split <;> omega

include size lo hi

theorem bounds :
    6*l ≤ p.dc l r+2 ∧ p.dc l r ≤ 6*l+5 ∧
    11*r ≤ p.de l r ∧ p.de l r ≤ 12*r+10 := by
  have := interval size l r
  unfold Small at size
  unfold dc de
  omega

theorem unique (hm : 1 ≤ m) (hn : 1 ≤ n)
    (cl : p.dc l r = p.dc m n) (er : p.de l r = p.de m n) :
    l = m ∧ r = n := by
  have one := interval size l r
  have two := interval size m n
  unfold Small at size
  unfold dc at cl
  have eq : l = m := by omega
  subst m
  unfold de at er
  constructor <;> omega

theorem paired (big : 30 ≤ p.dc l r) (many : 35 ≤ p.de l r) :
    1 ≤ l-2 ∧ 1 ≤ r-1 ∧
    p.dc (l-2) (r-1)+12 = p.dc l r ∧ p.de (l-2) (r-1)+12 = p.de l r := by
  have cap := bounds size lo hi
  have a : 5 ≤ l := by omega
  have b : 3 ≤ r := by omega
  unfold Small at size
  refine ⟨by omega,by omega,?_,?_⟩
  · unfold dc offset
    simp only [if_neg (show ¬l ≤ p.cut by omega), if_neg (show ¬l-2 ≤ p.cut by omega),
      if_neg (show ¬r = 1 by omega), if_neg (show ¬r-1 = 1 by omega)]
    omega
  unfold de
  omega

theorem aloneC (big : 54 ≤ p.dc l r) (few : p.de l r < 35) :
    1 ≤ l-1 ∧ p.dc (l-1) r+6 = p.dc l r ∧ p.de (l-1) r = p.de l r := by
  have cap := bounds size lo hi
  have a : 9 ≤ l := by omega
  have b : r ≤ 3 := by omega
  unfold Small at size
  refine ⟨by omega,?_,?_⟩
  · unfold dc offset
    simp only [if_neg (show ¬l ≤ p.cut by omega), if_neg (show ¬l-1 ≤ p.cut by omega)]
    omega
  unfold de
  omega

theorem aloneE (little : p.dc l r < 30) (many : 59 ≤ p.de l r) :
    1 ≤ r-1 ∧ p.dc l (r-1) = p.dc l r ∧ p.de l (r-1)+11 = p.de l r := by
  have cap := bounds size lo hi
  have a : l ≤ 5 := by omega
  have b : 5 ≤ r := by omega
  unfold Small at size
  refine ⟨by omega,?_,?_⟩
  · simp [dc, offset, show r ≠ 1 by omega, show r-1 ≠ 1 by omega]
  unfold de
  omega

def readC (p : Curve) (x : Nat) := (x+2-p.early)/6

def readE (p : Curve) (l y : Nat) :=
  let t := y-p.base
  max ((t+p.hold)/12) ((t-(l-p.delay)/2)/11)

theorem invert :
    p.readC (p.dc l r) = l ∧ p.readE l (p.de l r) = r := by
  have limits := interval size l r
  unfold Small at size
  simp only [readC,readE,dc,de]
  constructor <;> omega

end Curve

abbrev Lookup := Nat → Nat → Nat

/-- Use only the two observed clocks. Each subtraction is forced
by the ranges of *all* possible curves. -/
def reduce (small : Lookup) : Nat → Nat → Nat → Nat
  | 0,x,y => small x y
  | n+1,x,y =>
    if 30 ≤ x ∧ 35 ≤ y then reduce small n (x-12) (y-12)
    else if 54 ≤ x then reduce small n (x-6) y
    else if 59 ≤ y then reduce small n x (y-11)
    else small x y

def Fits (small : Lookup) :=
  ∀ i : Row, ∀ l : Fin 9, ∀ r : Fin 5,
    small ((curve i).dc (l.val+1) (r.val+1)) ((curve i).de (l.val+1) (r.val+1)) = key i

def readKey (small : Lookup) (x y : Nat) := reduce small (x+y) x y

variable {small : Lookup} (ok : Correct) (table : Fits small) (i : Row)
  {l r : Nat} (lo : 1 ≤ l) (hi : 1 ≤ r)

include ok table lo hi

theorem reduced (k : Nat) (fuel : l+r ≤ k) :
    reduce small k ((curve i).dc l r) ((curve i).de l r) = key i := by
  have size := (ok i).1
  induction k generalizing l r
  · omega
  rename_i k ih
  have bound := Curve.bounds size lo hi
  rw [reduce]
  split
  · rename_i h
    obtain ⟨a,b,f,g⟩ := Curve.paired size lo hi h.1 h.2
    rw [← f,← g, Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact ih a b (by omega)
  rename_i no
  split
  · rename_i h
    obtain ⟨a,f,g⟩ := Curve.aloneC size lo hi h (by omega)
    rw [← f,← g,Nat.add_sub_cancel]
    exact ih a hi (by omega)
  split
  · rename_i h
    obtain ⟨a,f,g⟩ := Curve.aloneE size lo hi (by omega) h
    rw [← f,← g,Nat.add_sub_cancel]
    exact ih lo a (by omega)
  simpa only [Nat.sub_add_cancel lo,Nat.sub_add_cancel hi] using
    table i ⟨l-1, by omega⟩ ⟨r-1, by omega⟩

theorem recovers : readKey small (time i l r).1 (time i l r).2 = key i := by
  have bound := Curve.bounds (ok i).1 lo hi
  apply reduced ok table i lo hi
  simp only [time]
  omega

end Pinwheel.Collective.Feedback.Drain
