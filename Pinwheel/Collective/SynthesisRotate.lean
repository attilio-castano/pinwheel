import Pinwheel.Collective.SynthesisOffsets

/-! The sharp duration with both an input and an output translation. -/
namespace Pinwheel.Collective.Synthesis

variable {f c w : Map} {k r m i j z : Int} {n t : Nat}

def SomeRoom (k : Int) (w : Map) (d : Int) :=
  ∀ q, 0 ≤ q → q < k-1 → ∃ i, q < w (i+d-k+2+2*q)-w i

def Good (k : Int) (w : Map) (b d q : Int) :=
  q < w (b+d+q+1)-w (b+k-1-q)

variable {b d q s e : Int}

theorem Good.translate (p : Period k m w) (ok : Good k w b d q) (z) : Good k w (b+z*k) d q := by
  unfold Good at *
  rw [show b+z*k+d+q+1 = b+d+q+1+z*k by omega,
    show b+z*k+k-1-q = b+k-1-q+z*k by omega,p.translate,p.translate]
  omega

theorem UnitSteps.trim (u : UnitSteps w) (i j z : Int) (lo : 0 ≤ z) (le : i ≤ j+z) :
    w i ≤ w j+z := by
  have := u.sorted _ _ le
  have := u.bound (show j ≤ j+z by omega)
  omega

/-- A single supply of waits suffices for every critical subinterval. -/
theorem Model.cover (a : Model k r m f c w) (hit : f b = b+d)
    (qty : c (b+k-1)-c (b+1) = q) (room : Good k w b d q)
    (lo : b ≤ j) (hi : j < b+k) (le : i ≤ j) (late : f j-i-(c j-c i) < d) :
    c j-c i < w (f j+1)-w i := by
  obtain ⟨after,_⟩ := a.critical hit lo hi le late
  have left := a.cuts.bound (show i ≤ b+k-1 by omega)
  have start := a.cuts.sorted (b+1) i (by omega)
  have right := a.cuts.sorted j (b+k-1) (by omega)
  have inc := a.gap lo
  have := a.cuts.sorted b (b+1) (by omega)
  have l := a.unit.trim i (b+k-1-q) (c i-c (b+1)) (by omega) (by omega)
  have u := a.unit.trim (b+d+q+1) (f j+1) (c (b+k-1)-c j) (by omega) (by omega)
  unfold Good at room
  omega

theorem Model.oneInterval (a : Model k r m f c w) (dist : Distance f n) (hit : f b = b+n)
    (qty : c (b+k-1)-c (b+1) = q) (room : Good k w b n q) : Realizes k w f n := by
  apply sufficient a
  refine ⟨dist.upper,?_⟩
  intro i j le count
  apply Int.le_of_not_gt
  intro late
  obtain ⟨z,lo,hi⟩ := window a.positive b j
  have h : f (b+z*k) = b+z*k+n := by rw [a.turn.translate,hit]; omega
  have p : c (b+z*k+k-1)-c (b+z*k+1) = q := by
    rw [show b+z*k+k-1 = b+k-1+z*k by omega,a.rank.translate,a.rank.right]
    omega
  exact Int.not_lt_of_ge count (a.cover h p (room.translate a.waits z) lo hi le late)

theorem Model.offsets (a : Model k r m f c w) (s e) :
    Model k r m (offset f s e) (fun j => c (j+s)) w := by
  have l := a.lift.offsets s e
  refine ⟨a.positive,l.order,l.turn,?_,?_,a.unit,a.waits⟩
  · intro j
    unfold offset
    rw [show j+1+s = j+s+1 by omega,a.count]
    split <;> split <;> omega
  intro j
  change c (j+k+s) = c (j+s)+r
  rw [show j+k+s = j+s+k by omega,a.rank]

theorem withOffsets (a : Model k r m f c w) (dist : Distance f d) (hit : f b = b+d)
    (qty : c (b+k-1)-c (b+1) = q) (align : b-s+k-1-q = i)
    (ok : q < w (i+n-k+2+2*q)-w i) : Realizes k w (offset f s (n-d-s)) n := by
  apply (a.offsets s (n-d-s)).oneInterval (b := b-s) (q := q)
  · have := dist.offsets s (n-d-s); rwa [show d+s+(↑n-d-s) = ↑n by omega] at this
  · unfold offset; rw [Int.sub_add_cancel,hit]; omega
  · rw [show b-s+k-1+s = b+k-1 by omega,show b-s+1+s = b+1 by omega,qty]
  unfold Good
  rw [align,show b-s+n+q+1 = i+n-k+2+2*q by omega]
  exact ok

theorem rotate (p : Waits k m w) (size : 2 ≤ k) (room : SomeRoom k w n) (l : Lift k f) :
    ∃ s e, Realizes k w (offset f s e) n := by
  obtain ⟨d,dist⟩ := l.turn.distance p.positive
  obtain ⟨b,hit⟩ := dist.hit
  have a := p.model l
  have bound := a.cuts.bound (show b+1 ≤ b+k-1 by omega)
  let q := cuts f (b+k-1)-cuts f (b+1)
  obtain ⟨i,here⟩ := room q bound.1 (by unfold q; omega)
  exact ⟨b+k-1-q-i,_,withOffsets a dist hit rfl (by omega) here⟩

theorem ramp.offsets (k b d a s e : Int) :
    offset (ramp k b d a) s e = ramp k (b-s) (d+s+e) a := by
  funext x
  unfold offset ramp
  rw [show x+s-b = x-(b-s) by omega]
  omega

theorem needOffsets (p : Waits k m w)
    (all : ∀ f, Lift k f → ∃ s e t, t ≤ n ∧ Realizes k w (offset f s e) t) : SomeRoom k w n := by
  intro q lo hi
  obtain ⟨s,e,t,le,program⟩ := all _ (ramp.lift p.positive 0 0 (k-1-q))
  rw [ramp.offsets,Int.zero_add] at program
  obtain ⟨x,h⟩ := (ramp.distance p.positive (0-s) (s+e) (by omega : 0 ≤ k-1-q)).hit
  have := program.bound x
  let i := 0-s+(k-1-q)
  refine ⟨i,?_⟩
  apply Int.lt_of_not_ge
  intro poor
  have := p.unit.sorted (i+(s+e)-k+2+2*q) (i+n-k+2+2*q) (by omega)
  have bad : w (i+(s+e)-k+2+2*q)-w i ≤ q := by omega
  apply ramp.obstruction (n := t) p lo hi bad
  rwa [show i-(k-1-q) = 0-s by unfold i; omega]

theorem universalOffsets (p : Waits k m w) (size : 2 ≤ k) :
    (∀ f, Lift k f → ∃ s e, Realizes k w (offset f s e) n) ↔ SomeRoom k w n := by
  constructor
  · intro all
    apply needOffsets p
    intro g l
    obtain ⟨s,e,ok⟩ := all _ l
    exact ⟨s,e,n,Nat.le_refl _,ok⟩
  intro room g
  exact rotate p size room

end Pinwheel.Collective.Synthesis
