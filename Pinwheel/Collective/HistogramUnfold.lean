import Pinwheel.Collective.HistogramDigit
import Pinwheel.Collective.HistogramDecode

/-! Recover the wrap count by a division of the A marginal.
This formula needs only two charges and the label. -/
namespace Pinwheel.Collective.Histogram

variable {u v w x y : Four} {g i j k n m : Int}
variable {p s d δ c e : Int}

def turns (n p c s d δ : Int) :=
  (((c-(s-d)/2)/n)/n - δ) % p

def restore (n g p c e δ : Int) :=
  let value := mix n c e
  let s := value % first n
  let d := value / first n
  let u := turns n p c s d δ
  unpack n g c e (s+first n*u) (d-u)

def readPhase (n g p origin c e : Int) :=
  restore n g p ((n+1)*g+1-(c-origin)/p) (n*g+1-(e-c-5)/p) ((c-origin)%p)

theorem liftPhase (i j : Int) (lo : 0 ≤ i) (hi : i < p) :
    (j+i-j%p)%p = i := by
  have eq := Int.emod_add_mul_ediv j p
  rw [show j+i-j%p = i+p*(j/p) by omega,Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt lo hi

theorem turns_eq (size : 2 ≤ n) (lo : 0 ≤ i) (hi : i < p)
    (sums : s + first n*i = v.b+v.a) (diff : d-i = v.b-v.a) :
    turns n p (dot (chargeC n 1) v) s d (digit n p v) = i := by
  unfold first at sums
  have split : s-d = 2*(v.a-n*n*i) := by grind
  have half : (s-d)/2 = v.a-n*n*i := by rw [split]; omega
  have count : dot (chargeC n 1) v - (s-d)/2 = n*(marginal v + n*i) := by
    rw [half]
    dsimp [dot,chargeC,marginal]
    grind
  rw [turns,count,Int.ediv_eq_of_eq_mul_right (by omega) rfl,Int.add_mul_ediv_left _ _ (by omega)]
  exact liftPhase _ _ lo hi

theorem digits_eq (size : 2 ≤ n) (ok : valid v g) (fit : g < p*first n) :
    restore n g p (dot (chargeC n 1) v) (dot (chargeE n 1) v) (digit n p v) = v := by
  have pos : 0 < first n := by
    have := Int.mul_le_mul size size (by decide) (by omega)
    rw [first,Int.mul_assoc]
    omega
  have bounds : 0 ≤ v.b+v.a ∧ v.b+v.a ≤ g := by unfold valid total at ok; omega
  let i := (v.b+v.a)/first n
  have lo : 0 ≤ i := Int.ediv_nonneg bounds.1 (by omega)
  have hi : i < p := Int.ediv_lt_of_lt_mul pos (by omega)
  have sums := Int.emod_add_mul_ediv (v.b+v.a) (first n)
  simp only [restore,linear,Int.add_mul_emod_self_left,Int.add_mul_ediv_left _ _ (Int.ne_of_gt pos)]
  rw [turns_eq size lo hi sums (by unfold i; omega),show (v.b+v.a)%first n+first n*i =
    v.b+v.a from sums,show (v.b+v.a)/first n+(v.b-v.a)-i = v.b-v.a by unfold i; omega]
  exact extract n ok

theorem readPhase_eq {t w : Int} (size : 2 ≤ n) (pos : 0 < p)
    (ok : valid v g) (fit : g < p*first n) (stamp : δ = digit n p v)
    (sw : 0 ≤ w) (ew : w < p)
    (a : c = t+δ+p*((n+1)*g+1-dot (chargeC n 1) v))
    (b : e = c+5+w+p*(n*g+1-dot (chargeE n 1) v)) :
    readPhase n g p t c e = v := by
  have lo : 0 ≤ δ := by rw [stamp]; exact Int.emod_nonneg _ (by omega)
  have hi : δ < p := by rw [stamp]; exact Int.emod_lt_of_pos _ pos
  have lc : c-t = δ+p*((n+1)*g+1-dot (chargeC n 1) v) := by omega
  have re : e-c-5 = w+p*(n*g+1-dot (chargeE n 1) v) := by omega
  rw [readPhase,lc,re,residue lo hi,residue sw ew,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt lo hi,stamp]
  exact digits_eq size ok fit

end Pinwheel.Collective.Histogram
