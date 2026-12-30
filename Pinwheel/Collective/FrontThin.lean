import Pinwheel.Collective.FrontChain
import Pinwheel.Collective.FrontWidth

/-! Make only the calendar comparisons that can release to real destinations. -/
namespace Pinwheel.Collective.Front

open Synthesis

variable {k m h b i j l r z B : Int} {w f g : Map} {n t : Nat}

variable {p : Paths} {P Q : Map} {x : Int}

/-- A slot is live only if running at full speed from here
could terminate at some output phase. -/
def Live (k h : Int) (n t : Nat) (Q : Map) (x : Int) :=
  ∃ j, 0 ≤ j ∧ j < h ∧ (x+n-t)%k = Q j%k

open Classical in
noncomputable def thin (k h : Int) (p : Paths) (n : Nat) (Q f : Map) (t : Nat) (x : Int) :=
  if Live k h n t Q x then pulse k h p n f t x else pulse k h p n Q t x

noncomputable def narrow (k h : Int) (p : Paths) (n : Nat) (Q f : Map) :=
  (List.range n).map (thin k h p n Q f)

def Uses (h : Int) (Q f : Map) := ∀ i, 0 ≤ i → i < h → ∃ j, 0 ≤ j ∧ j < h ∧ f i = Q j

theorem Live.period (k h n t Q x) : Live k h n t Q (x+k) ↔ Live k h n t Q x := by
  simp only [Live,show x+k+↑n-↑t = x+↑n-↑t+k by omega,Int.add_emod_right]

theorem Lines.thinDate (a : Lines k h n w p) (time : t < n) (Q f) :
    Date k w (thin k h p n Q f t) := by
  have openDay := a.date time f
  have shut := a.date time Q
  constructor
  · intro i; unfold thin; split
    · exact openDay.move i
    exact shut.move i
  · intro i go; unfold thin; split
    · exact openDay.force _ go
    exact shut.force _ go
  intro i; unfold thin
  rw [openDay.turn,shut.turn]
  have := Live.period k h n t Q i
  split <;> split <;> first | rfl | grind

theorem Lines.atRef (a : Lines k h n w p) (time : t < n) (lo : 0 ≤ i) (hi : i < h)
    (behind : wall n f t i < p t i) :
    pulse k h p n f t (p t i) = p (t+1) i := by
  have := a.move t time i lo hi
  unfold pulse
  split
  · rename_i hit
    obtain ⟨j,l,r,wait,_,eq⟩ := hit
    have := a.unique (by omega) l r lo hi eq; subst j; exact wait.symm
  rename_i free
  have ne : p (t+1) i ≠ p t i := fun e => free ⟨i,lo,hi,e,behind,rfl⟩
  omega

theorem Lines.thinStep (a : Lines k h n w p) (y : Target k h n p f) (onGrid : Uses h Q f)
    (lower : Q i ≤ f i) (time : t < n) (lo : 0 ≤ i) (hi : i < h) :
    thin k h p n Q f t (follow p n f t i) = follow p n f (t+1) i := by
  rw [← a.step y time lo hi]
  unfold thin; split
  · rfl
  rename_i dead
  have behind : wall n f t i < p t i := by
    apply Int.lt_of_not_ge
    intro ahead
    obtain ⟨j,l,r,eq⟩ := onGrid i lo hi
    apply dead
    refine ⟨j,l,r,?_⟩
    rw [follow,Int.max_eq_right ahead,← eq]; unfold wall; congr 1; omega
  rw [follow,Int.max_eq_left (Int.le_of_lt behind),a.atRef time lo hi behind,
    a.atRef time lo hi (show wall n Q t i < p t i by unfold wall at *; omega)]

theorem Lines.narrowPlay (a : Lines k h n w p) (y : Target k h n p f)
    (onGrid : Uses h Q f) (lower : Q i ≤ f i) (lo : 0 ≤ i) (hi : i < h) :
    run (narrow k h p n Q f) (p 0 i) = f i := by
  have fit := y.fits i lo hi
  have every (t : Nat) (ok : t ≤ n) :
      run ((List.range t).map (thin k h p n Q f)) (p 0 i) = follow p n f t i := by
    induction t
    · simp [follow,wall,run]; omega
    rename_i t ih
    rw [List.range_succ,List.map_append]
    unfold run
    rw [List.foldl_append]
    have last := ih (by omega)
    unfold run at last
    rw [last]
    exact a.thinStep y onGrid lower ok lo hi
  rw [narrow,every _ (by omega)]
  unfold follow wall; omega

theorem Lines.narrowValid (a : Lines k h n w p) (Q f) :
    ∀ d ∈ narrow k h p n Q f, Date k w d := by
  intro d mem
  obtain ⟨t,u,rfl⟩ := List.mem_map.mp mem
  exact a.thinDate (List.mem_range.mp u) Q f

open Booking (joint width)
variable {q u : Nat} {table : Fin q → Map}

noncomputable def stream (k h : Int) (p : Paths) (n : Nat) (Q : Map)
    (table : Fin q → Map) : Catalan.Columns q :=
  (List.range n).map (fun t u => Synthesis.bits (thin k h p n Q (table u) t))

theorem Best.thinSent (a : Best h f table) (size : 0 < h) (k p n Q) :
    (stream k h p n Q table).map joint = (narrow k h p n Q f).map Synthesis.bits := by
  unfold stream narrow
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro t _
  funext j
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply,joint,decide_eq_true_eq]
  by_cases live : Live k h n t Q (2*j)
  · simp only [Synthesis.bits,decide_eq_true_eq,thin,if_pos live]
    have equiv (v) := bits.read k h p n v t j
    simp only [Synthesis.bits,decide_eq_true_eq] at equiv
    simp only [equiv,a.hold,not_exists]
  obtain ⟨⟨v,_⟩,_⟩ := a 0 (by omega) size
  simp only [Synthesis.bits,decide_eq_true_eq,thin,if_neg live]
  exact ⟨fun e => e v,fun e _ => e⟩

theorem Lines.thinBooking (a : Lines (width u) h n (even (width u)) p)
    (y : Target (width u) h n p f) (onGrid : Uses h Q f) (lower : Q i ≤ f i)
    (best : Best h f table) {x : Nat} (lo : 0 ≤ i) (hi : i < h)
    (start : (x : Int) = p 0 i+z*width u) :
    (Booking.best u ((stream (width u) h p n Q table).map joint) x : Int) = f i+z*width u := by
  let ds := narrow (width u) h p n Q f
  have pos : 0 < width u := Int.natCast_pos.mp a.positive
  have encoded : (ds.map Synthesis.bits).map (issue u) = ds := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun d h => issue.bits pos (a.narrowValid Q f d h))).trans
      (List.map_id _)
  rw [← issue.best,best.thinSent (by omega),encoded,start,(run.period (a.narrowValid Q f)).translate,
    a.narrowPlay y onGrid lower lo hi]

theorem Placement.thinTransfer (src : Placement (width u) h P) (dst : Placement (width u) h Q)
    (ok : Room P Q (even (width u)) n) (speed : Speed h B P Q n) (a : Catalan.Leg h B table) :
    Transfer u h P Q (Catalan.earliest h B table)
      (stream (width u) h (src.lane Q (even (width u)) n) n Q (project Q table)) := by
  have cal := even.calendar (k := width u) (by have := src.size; have := src.labels; omega)
  constructor
  · intro i lo hi
    have := a.result.delay i lo hi; omega
  intro i x z lo hi phase
  rw [← src.start ok i] at phase
  refine (src.lines dst cal n).thinBooking (src.target dst cal ok speed a.result) ?_ ?_
    (dst.group a) lo hi phase
  · intro j l r
    have := a.result.delay j l r
    exact ⟨_,by omega,this.2.2,rfl⟩
  exact dst.mono (a.result.delay _ lo hi).1

end Pinwheel.Collective.Front
