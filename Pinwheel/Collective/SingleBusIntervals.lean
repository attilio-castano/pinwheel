import Pinwheel.Collective.SingleBusTime

/-! A programming criterion for a single sample of a movable waveform.
Subtract the least displacement. Every independent path delay contributes
either d or D−d, according to which end of the comparison it moves. -/
namespace Pinwheel.Collective.SingleBus

namespace Intervals

inductive Reach (d : Nat) : List Bool → Nat → Prop
  | nil : Reach d [] 0
  | step {rest t} (path : Reach d rest t) (sign : Bool) (lag : Fin (d+1)) :
      Reach d (sign :: rest) (t + if sign then lag.val else d-lag.val)

variable {d n m r t : Nat} {signs : List Bool}

theorem Reach.bound (path : Reach d signs t) : t ≤ signs.length*d := by
  induction path
  · simp
  rename_i rest t tail sign lag ih
  rw [List.length_cons,Nat.succ_mul]
  split <;> omega

theorem full : Reach d signs t ↔ t ≤ signs.length*d := by
  refine ⟨Reach.bound,?_⟩
  induction signs generalizing t
  · simp only [List.length_nil,Nat.zero_mul,Nat.le_zero]
    rintro rfl
    exact .nil
  rename_i sign rest ih
  rw [List.length_cons,Nat.succ_mul]
  intro ok
  have tail := ih (t:=t-d) (by omega)
  cases sign
  · have go := tail.step false ⟨d-t,by omega⟩
    simpa only [Bool.false_eq_true,if_false,show t-d+(d-(d-t)) = t by omega] using go
  have go := tail.step true ⟨min d t,by omega⟩
  simpa only [if_true,show t-d+min d t = t by omega] using go

def Works (pos : Fin n → Nat) (r : Nat) (f : Fin n → Bool) :=
  ∃ wave : Nat → Bool, ∀ x, ∀ z ≤ r, wave (pos x + z) = f x

def Covers (pos : Fin n → Nat) (signs : List Bool) (d : Nat) (f : Fin n → Bool) :=
  ∃ wave : Nat → Bool, ∀ x z, Reach d signs z → wave (pos x + z) = f x

def Compatible (pos : Fin n → Nat) (r : Nat) (f : Fin n → Bool) :=
  ∀ x y, pos x ≤ pos y + r → pos y ≤ pos x + r → f x = f y

def Universal (pos : Fin n → Nat) (r : Nat) := ∀ f, Works pos r f

def program (pos : Fin n → Nat) (r : Nat) (f : Fin n → Bool) (u : Nat) :=
  (List.finRange n).any fun x => decide (pos x ≤ u ∧ u ≤ pos x + r) && f x

variable {pos : Fin n → Nat} {f : Fin n → Bool}

theorem timing : Covers pos signs d f ↔ Works pos (signs.length*d) f := by
  simp only [Covers,Works,full]

theorem compile (ok : Compatible pos r f) (x : Fin n) (z : Nat) (noise : z ≤ r) :
    program pos r f (pos x+z) = f x := by
  apply Bool.eq_iff_iff.mpr
  simp only [program,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨y,_,⟨a,b⟩,v⟩
    exact (ok x y (by omega) (by omega)).trans v
  exact fun e => ⟨x,List.mem_finRange _,⟨by omega,by omega⟩,e⟩

theorem criterion : Works pos r f ↔ Compatible pos r f := by
  refine ⟨?_,fun h => ⟨_,compile h⟩⟩
  rintro ⟨v,h⟩ x y a b
  rw [← h x (pos y-pos x) (by omega),← h y (pos x-pos y) (by omega)]
  congr 1
  omega

theorem separate : Universal pos r ↔
    ∀ x y, pos x ≤ pos y+r → pos y ≤ pos x+r → x=y := by
  constructor
  · intro ok x y l w
    have v := criterion.mp (ok (fun z => decide (z=x))) x y l w
    simpa [eq_comm] using v
  intro eq f
  exact criterion.mpr fun x y l w => congrArg f (eq x y l w)

theorem distinct {g : Fin n → Fin m} (inj : Function.Injective g) :
    ((List.finRange n).map g).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange n).imp (fun v h => v (inj h))

theorem size {g : Fin n → Fin m} (inj : Function.Injective g) : n ≤ m := by
  have a := (distinct inj).length_le_of_subset (l₂:=List.finRange m) (fun y _ => List.mem_finRange y)
  simpa using a

theorem fullImage {g : Fin n → Fin n} (inj : Function.Injective g) : Function.Surjective g := by
  intro x
  apply Classical.byContradiction
  intro lost
  have fresh : x ∉ (List.finRange n).map g := by simpa using lost
  have a := (List.nodup_cons.mpr ⟨fresh,distinct inj⟩).length_le_of_subset
    (l₂:=List.finRange n) (fun y _ => List.mem_finRange y)
  simp at a
  omega

theorem span {o w : Nat} (u : Universal pos r)
    (bounds : ∀ x, o ≤ pos x ∧ pos x ≤ o + w) :
    (n-1)*(r+1) ≤ w := by
  let tag (x : Fin n) : Fin (w/(r+1)+1) :=
    ⟨(pos x-o)/(r+1),Nat.lt_succ_of_le (Nat.div_le_div_right (by have := bounds x; omega))⟩
  have inj : Function.Injective tag := by
    intro x y eq
    have q : (pos x-o)/(r+1) = (pos y-o)/(r+1) := congrArg Fin.val eq
    have a := Nat.div_add_mod (pos x-o) (r+1)
    have c := Nat.div_add_mod (pos y-o) (r+1)
    rw [q] at a
    have h := Nat.mod_lt (pos x-o) (show 0 < r+1 by omega)
    have k := Nat.mod_lt (pos y-o) (show 0 < r+1 by omega)
    have l := bounds x
    have m := bounds y
    exact separate.mp u _ _ (by omega) (by omega)
  have := size inj
  have nonneg := Nat.zero_le (w/(r+1))
  exact (Nat.le_div_iff_mul_le (show 0 < r+1 by omega)).mp (by omega)

theorem attain (r : Nat) : Universal (n:=n) (fun x => x.val*(r+1)) r := by
  rw [separate]
  intro x y a b
  apply Fin.ext
  have rule (i j : Nat) (h : i*(r+1) ≤ j*(r+1)+r) : i ≤ j := by
    have : i*(r+1) < (j+1)*(r+1) := by rw [Nat.succ_mul]; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
  exact Nat.le_antisymm (rule _ _ a) (rule _ _ b)

end Intervals

end Pinwheel.Collective.SingleBus
