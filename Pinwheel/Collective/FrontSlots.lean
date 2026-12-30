import Pinwheel.Collective.FrontThin

/-! Each logical threshold has a unique physical decision. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

variable {p : Paths} {P Q H : Map} {x : Int} {u : Nat}

def target (p : Paths) (n t : Nat) (i : Int) := p t i+n-t

structure Site (k h : Int) (n : Nat) (p : Paths) (Q : Map) (t : Nat) (x i j : Int) : Prop where
  time : t < n
  lo : 0 ≤ i
  lt : i < j
  hi : j < h
  paused : p (t+1) i = p t i
  phase : x = p t i%k
  arrive : target p n t i = Q j

variable (a : Lines k h n w p)
include a

theorem Lines.drop (time : t < n) (lo : 0 ≤ i) (hi : i < h) :
    target p n (t+1) i ≤ target p n t i ∧ target p n t i ≤ target p n (t+1) i+1 := by
  have := a.move t time i lo hi
  unfold target; omega

theorem Lines.falls (le : t ≤ u) (time : u ≤ n) (lo : 0 ≤ i) (hi : i < h) :
    target p n u i ≤ target p n t i := by
  induction le
  · omega
  rename_i u _ ih
  have := ih (by omega)
  exact Int.le_trans (a.drop (t := u) (by omega) lo hi).1 this

theorem Lines.cross (lo : 0 ≤ i) (hi : i < h) (time : u ≤ n)
    (early : z ≤ target p n 0 i) (late : target p n u i < z) :
    ∃ t, t < u ∧ target p n t i = z ∧ p (t+1) i = p t i := by
  induction u
  · omega
  rename_i u ih
  change target p n (u+1) i < z at late
  by_cases before : target p n u i < z
  · obtain ⟨t,hit,atZ,still⟩ := ih (by omega) before
    exact ⟨t,by omega,atZ,still⟩
  have := a.drop (t := u) (by omega) lo hi
  refine ⟨u,by omega,by omega,?_⟩
  unfold target at *; omega

theorem Lines.site (dst : Placement k h Q)
    (finish : p n i = Q i) (reach : Q j ≤ p 0 i+n) (lo : 0 ≤ i) (lt : i < j) (hi : j < h) :
    ∃ t x, Site k h n p Q t x i j := by
  have := dst.gap (Int.le_of_lt lt)
  obtain ⟨t,hit,atZ,still⟩ := a.cross (z := Q j) lo (by omega) (Nat.le_refl n)
    (by unfold target; omega) (by unfold target; omega)
  exact ⟨_,_,hit,lo,lt,hi,still,rfl,atZ⟩

theorem Site.once {y : Int} (l : Site k h n p Q t x i j) (r : Site k h n p Q u y i j) :
    t = u ∧ x = y := by
  have t0 := l.time; have t1 := r.time
  have start := l.lo; have stop := l.hi; have more := l.lt
  have h0 := l.paused; have h1 := r.paused
  have eq0 := l.arrive; have eq1 := r.arrive
  rcases Nat.lt_trichotomy t u with lt|e|gt
  · have := a.falls (show t+1 ≤ u by omega) (by omega) start (by omega : i < h)
    unfold target at *; omega
  · subst u; exact ⟨rfl,l.phase.trans r.phase.symm⟩
  have := a.falls (show u+1 ≤ t by omega) (by omega) start (by omega : i < h)
  unfold target at *; omega

theorem Site.unique {v : Int} (dst : Placement k h Q)
    (s : Site k h n p Q t x i j) (r : Site k h n p Q t x l v) : i = l ∧ j = v := by
  have time := s.time
  have ll := s.lo; have hl := s.hi; have gap := s.lt
  have lr := r.lo; have hr := r.hi; have gap' := r.lt
  have same := a.unique (by omega) ll (by omega) lr (by omega) (s.phase.symm.trans r.phase)
  have left := s.arrive; have right := r.arrive
  rw [same] at left
  have := dst.gap (i := j) (j := v)
  have := dst.gap (i := v) (j := j)
  exact ⟨same,by rcases Int.le_total j v with le|ge <;> grind⟩

theorem Site.read (dst : Placement k h Q) (s : Site k h n p Q t x i j) (f : Map) :
    thin k h p n Q (Q ∘ f) t x = x+1 ↔ j ≤ f i := by
  have lo := s.lo; have hi := s.hi; have more := s.lt; have time := s.time
  have final := s.arrive
  unfold target at final
  have live : Live k h n t Q x := by
    refine ⟨j,by omega,hi,?_⟩
    rw [s.phase,← final]
    simp only [Int.add_sub_assoc,Int.emod_add_emod]
  unfold thin pulse
  rw [if_pos live]
  have phase : p t i%k = x%k := by simp [s.phase]
  split
  · rename_i hit
    obtain ⟨y,l,r,_,still,eq⟩ := hit
    have := a.unique (by omega) lo (by omega) l r (phase.trans eq.symm)
    subst y
    unfold wall Function.comp at still
    have := dst.mono (i := j) (j := f i)
    constructor
    · omega
    intro le; have := this le; omega
  rename_i free
  refine ⟨fun _ => ?_,fun _ => rfl⟩
  apply Int.le_of_not_gt
  intro lt
  have := dst.gap (Int.le_of_lt lt)
  apply free
  exact ⟨i,lo,by omega,s.paused,by unfold wall Function.comp; omega,phase⟩

omit a

theorem Placement.within (d : Placement k h Q) (lo : 0 ≤ i) (hi : i < h) :
    Q 0 ≤ Q i ∧ Q i < Q 0+k := by
  have := d.mono lo
  have := d.gap (show i ≤ 0+h by omega)
  rw [d.turn] at this; omega

theorem Placement.locate (d : Placement k h Q) (lo : 0 ≤ i) (hi : i < h)
    (left : Q 0 ≤ z) (right : z < Q 0+k) (eq : z%k = Q i%k) : z = Q i := by
  have := d.within lo hi
  rcases Int.lt_trichotomy z (Q i) with lt|e|gt
  · exact (apart lt (by omega) eq).elim
  · exact e
  exact (apart gt (by omega) eq.symm).elim

theorem change (dst : Placement k h Q) (time : t < n) (u : 0 ≤ x) (v : x < k)
    (above : ∀ i, 0 ≤ i → i < h → i ≤ f i ∧ f i < h)
    (diff : thin k h p n Q (Q ∘ f) t x ≠ thin k h p n Q Q t x) :
    ∃ i j, Site k h n p Q t x i j ∧ j ≤ f i := by
  have enough : Hold k h p n (Q ∘ f) t x → Hold k h p n Q t x := by
    rintro ⟨i,lo,hi,wait,early,atX⟩
    have := dst.mono (above i lo hi).1
    refine ⟨i,lo,hi,wait,?_,atX⟩
    unfold wall Function.comp at *; omega
  have both : Live k h n t Q x ∧ Hold k h p n Q t x ∧ ¬ Hold k h p n (Q ∘ f) t x := by
    unfold thin pulse at diff
    split at diff <;> grind
  obtain ⟨⟨j,l,r,eq⟩,⟨i,lo,hi,wait,early,atX⟩,openNow⟩ := both
  obtain ⟨lower,top⟩ := above i lo hi
  have free : target p n t i ≤ Q (f i) := by
    apply Int.le_of_not_gt
    intro lt
    apply openNow
    exact ⟨i,lo,hi,wait,by unfold target at lt; unfold wall Function.comp; omega,atX⟩
  have start : Q i < target p n t i := by unfold target; unfold wall at early; omega
  rw [Int.emod_eq_of_lt u v] at atX
  have exactLabel : target p n t i = Q j := by
    have := dst.within lo hi
    have := dst.within (by omega) top
    apply dst.locate l r (by omega) (by omega)
    unfold target
    rw [← eq,← atX]
    simp only [Int.add_sub_assoc,Int.emod_add_emod]
  have lt : i < j := by
    apply Int.lt_of_not_ge; intro le; have := dst.mono le; omega
  refine ⟨i,j,⟨time,lo,lt,r,wait,atX.symm,exactLabel⟩,?_⟩
  apply Int.le_of_not_gt; intro gt; have := dst.gap (Int.le_of_lt gt); omega

end Pinwheel.Collective.Front
