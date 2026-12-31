import Pinwheel.Collective.TallyLeast

/-! Decoders for the two claimed extremes. In a price (X,Y),
X counts disjoint pairs of active symbols and Y counts nonadjacent symbols. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

def shortX (n : Int) : Four := ⟨n-1,0,1,0⟩
def shortY (n : Int) : Four := ⟨n,n,n-1,0⟩
def longX (n d : Int) : Four := ⟨n,0,d,0⟩
def longY (n : Int) : Four := ⟨n,n-1,n,0⟩

def shortRead (n g x y : Int) : Four :=
  let a := (n*x+(n-1)*y) % (n*(n-1))
  let h := (x-a)/(n-1)
  let z := g-(y+a)/n
  ⟨h,g-h-a-z,a,z⟩

def longRead (n d inv g x y : Int) : Four :=
  let bothB := (inv*(x-n*y)) % (n*n-d)
  let a := (n*y-x-n*(n-1)*bothB)/(n*n-d)
  let b := n*(bothB+a)-y
  ⟨bothB-b,b,a,g-bothB-a⟩

theorem shortDecode (size : 2 ≤ n) (fit : g < n*(n-1)) (ok : valid v g) :
    shortRead n g (dot (shortX n) v) (dot (shortY n) v) = v := by
  let i := dot (shortX n) v
  let j := dot (shortY n) v
  have mixed : n*i+(n-1)*j = v.a+n*(n-1)*(2*v.h+v.b+v.a) := by
    dsimp [i,j,shortX,shortY,dot]
    grind
  have split : i-v.a = (n-1)*v.h := by dsimp [i,shortX,dot]; grind
  have rest : j+v.a = n*(v.h+v.b+v.a) := by dsimp [j,shortY,dot]; grind
  unfold valid total at ok
  have less : v.a < n*(n-1) := by omega
  rw [shortRead,mixed,Int.add_mul_emod_self_left,Int.emod_eq_of_lt ok.2.2.2.1 less,
    Int.ediv_eq_of_eq_mul_right (by omega) split,Int.ediv_eq_of_eq_mul_right (by omega) rest]
  apply Four.ext <;> dsimp <;> omega

theorem bezout (k l : Nat) :
    ∃ u v : Int, u*k+v*l = (k.gcd l : Int) := by
  induction k,l using Nat.gcd.induction
  · exact ⟨0,1,by simp⟩
  rename_i m n pos ih
  obtain ⟨u,v,eq⟩ := ih
  have cast := congrArg Int.ofNat (Nat.mod_add_div n m)
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at cast
  refine ⟨v-u*(n/m : Nat),u,?_⟩
  rw [Nat.gcd_rec,← eq]
  grind

theorem Cop.bezout (ok : Cop a b) (pos : 0 < a) (lo : 0 ≤ b) :
    ∃ i j : Int, i*a+j*b = 1 := by
  have g : a.gcd b = 1 := by
    have := Int.gcd_pos_of_ne_zero_left b (Int.ne_of_gt pos)
    apply Classical.byContradiction
    intro no
    exact ok _ (by omega) (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
  obtain ⟨i,j,eq⟩ := Tally.bezout a.natAbs b.natAbs
  change a.natAbs.gcd b.natAbs = 1 at g
  rw [g,Int.natCast_one,Int.natAbs_of_nonneg (by omega),Int.natAbs_of_nonneg lo] at eq
  exact ⟨i,j,eq⟩

def Inverse (n d i : Int) := ∃ j, i*(n-d) + j*(n*n-d) = 1

theorem Least.inverse (h : Least n d) : ∃ i, Inverse n d i := by
  have := h.size
  have := h.lo
  have := h.hi
  obtain ⟨a,b,e⟩ := h.cop.bezout (by omega) (by omega)
  obtain ⟨c,f,g⟩ := h.prev.bezout (by omega) (by omega)
  refine ⟨(a+b)*n*f-b*c*(n-1)-b*f*(n-d)-(a+b)*c,(a+b)*c,?_⟩
  have one : (a*n+b*d)*(c*(n-1)+f*(n-d)) = 1 := by rw [e,g]; rfl
  grind

theorem longDecode (inv : Inverse n d i) (fit : g < n*n-d) (ok : valid v g) :
    longRead n d i g (dot (longX n d) v) (dot (longY n) v) = v := by
  obtain ⟨j,ij⟩ := inv
  let l := dot (longX n d) v
  let r := dot (longY n) v
  have both : n*r-l = n*(n-1)*(v.h+v.b)+(n*n-d)*v.a := by
    dsimp [r,l,dot,longX,longY]
    grind
  have mixed : i*(l-n*r) = (v.h+v.b)+(n*n-d)*(-j*(v.h+v.b)-i*(v.h+v.b+v.a)) := by
    grind
  have split : n*r-l-n*(n-1)*(v.h+v.b) = (n*n-d)*v.a := by omega
  have lessB : n*(v.h+v.b+v.a)-r = v.b := by dsimp [r,dot,longY]; grind
  unfold valid total at ok
  have lo : 0 ≤ v.h+v.b := by omega
  have hi : v.h+v.b < n*n-d := by omega
  rw [longRead,mixed,Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo hi,
    Int.ediv_eq_of_eq_mul_right (by omega) split,lessB]
  apply Four.ext <;> dsimp <;> omega

theorem shortWins (size : 2 ≤ n) (fit : g < n*(n-1)) :
    Unique (shortX n) (shortY n) g := by
  intro u v a b l r
  rw [← shortDecode size fit a,l,r,shortDecode size fit b]

theorem Least.longWins (h : Least n d) (fit : g < n*n-d) :
    Unique (longX n d) (longY n) g := by
  obtain ⟨i,inv⟩ := h.inverse
  intro u v a b l r
  rw [← longDecode inv fit a,l,r,longDecode inv fit b]

end Pinwheel.Collective.Tally
