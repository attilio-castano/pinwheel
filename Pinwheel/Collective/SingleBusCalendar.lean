import Pinwheel.Collective.SingleBusTime

/-! A time interval reserved on the shared bus. Only five of the six
emitters send short events. The table occupies the whole last interval. -/
namespace Pinwheel.Collective.SingleBus

def arm (i : Port) (q : Pitch) : Nat :=
  match i.val with
  | 0 => 256
  | 1 => 280
  | 2 => 336
  | 3 => 448
  | 4 => q.mark
  | _ => q.beginAt

def endAt (i : Port) (q : Pitch) := if i.val < 5 then arm (i+1) q else q.release

def length (i : Port) (q : Pitch) := if i.val < 5 then 4 else q.size

def lead (x : Address) (b : Board) (i : Port) (q : Pitch := .plain) : Nat :=
  match i.val with
  | 0 => 256 + q.pos (x.val % 2)
  | 1 => 280 + q.pos (x.val % 4) + b.lag 0 1
  | 2 => 336 + q.pos (x.val % 8) + b.lag 0 1 + b.lag 1 2
  | 3 => 448 + q.pos (x.val % 16) + b.lag 0 1 + b.lag 1 2 + b.lag 2 3
  | 4 => marker x q
  | _ => origin x b q

def contact (x : Address) (b : Board) (i j : Port) (q : Pitch) := lead x b i q + b.lag i j

abbrev Wire := Nat → Bool
abbrev Outputs := Port → Wire

def pulse (u t : Nat) := decide (u ≤ t ∧ t < u+4)

def play (f : Table) (u : Nat) (q : Pitch) (t : Nat) :=
  if u ≤ t ∧ t < u+q.size then !cell f (t-u) q else false

def intent (f : Table) (x : Address) (b : Board) (q : Pitch) (i : Port) : Wire :=
  if i.val < 5 then pulse (lead x b i q) else
  if i.val = 5 then play f (origin x b q) q else fun _ => false

def sinking (b : Board) (v : Outputs) (i j : Port) (t : Nat) :=
  v i (t - b.lag i j)

def line (b : Board) (v : Outputs) (j : Port) (t : Nat) :=
  !(List.finRange 6).any (fun i => sinking b v i.castSucc j t)

variable (f : Table) (x : Address) (b : Board) (i j : Port) (q : Pitch)

theorem ordered : ∀ a c : Port, a.val < c.val → c.val ≤ 5 → endAt a q ≤ arm c q := by
  cases q <;> decide +kernel

theorem short : ∀ a : Port, a.val ≤ 5 → arm a q < endAt a q ∧ endAt a q ≤ q.release := by
  cases q <;> decide +kernel

theorem steps : ∀ y : Address, ∀ k : Fin 4,
    q.pos (y.val % 2^(k.val+1)) = q.pos (y.val % 2^k.val) + q.move k.val * digit y k.val := by
  cases q <;> decide +kernel

theorem gaps : ∀ y : Address,
    256 + q.pos (y.val%2) + 6 ≤ 280 ∧
    280 + q.pos (y.val%4) + 8 ≤ 336 ∧
    336 + q.pos (y.val%8) + 10 ≤ 448 ∧
    448 + q.pos (y.val%16) + 12 ≤ q.mark ∧
    q.mark ≤ marker y q ∧ marker y q + 7 ≤ q.beginAt ∧
    q.beginAt + q.pos (packed y) + 10 + q.size ≤ q.release := by
  cases q <;> decide +kernel

theorem separate (src : i.val ≤ 5) :
    arm i q ≤ lead x b i q ∧ contact x b i j q + length i q ≤ endAt i q := by
  have lag := b.bound i j
  have a := b.bound 0 1
  have c := b.bound 1 2
  have d := b.bound 2 3
  have r := b.room.1
  have m := gaps q x
  have cases : ∀ u : Port, u.val ≤ 5 → u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by decide +kernel
  rcases cases i src with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [lead,contact,endAt,arm,length,origin,
    show (3 : Port).val = 3 from rfl,show (4 : Port).val = 4 from rfl,
    show (5 : Port).val = 5 from rfl] at *
  all_goals (try split at lag) <;> omega

theorem occupied {t : Nat} (src : i.val ≤ 5)
    (low : sinking b (intent f x b q) i j t) :
    arm i q ≤ t ∧ t < endAt i q := by
  have h := separate x b i j q src
  unfold contact at h
  have nonzero : ∀ u : Port, 0 < arm u q := by cases q <;> decide +kernel
  have pos := nonzero i
  by_cases first : i.val < 5
  · simp [sinking,intent,first,pulse,length] at low h
    omega
  have e : i = 5 := Fin.ext (by change i.val = 5; omega)
  subst i
  change q.beginAt ≤ t ∧ t < q.release
  change q.beginAt ≤ origin x b q ∧ origin x b q + b.lag 5 j + q.size ≤ q.release at h
  change play f (origin x b q) q (t-b.lag 5 j) at low
  unfold play at low
  split at low <;> simp_all only [Bool.false_eq_true]
  omega

theorem isolates {t : Nat} (src : i.val ≤ 5)
    (lo : arm i q ≤ t) (hi : t < endAt i q) :
    line b (intent f x b q) j t = !sinking b (intent f x b q) i j t := by
  unfold line
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k,_,h⟩
    have w : k.castSucc.val ≤ 5 := Nat.le_of_lt_succ k.isLt
    have hit := occupied f x b k.castSucc j q w h
    have e : k.castSucc = i := by
      apply Fin.ext
      rcases Nat.lt_trichotomy k.castSucc.val i.val with l|l|l
      · have := ordered q _ _ l src
        omega
      · exact l
      have := ordered q _ _ l w
      omega
    rwa [e] at h
  intro h
  exact ⟨⟨i.val,by omega⟩,List.mem_finRange _,h⟩

theorem first {t : Nat} (src : i.val < 5) (lo : arm i q ≤ t) (hi : t ≤ contact x b i j q) :
    line b (intent f x b q) j t = decide (t < contact x b i j q) := by
  have h := separate x b i j q (by omega)
  rw [length,if_pos src] at h
  rw [isolates f x b i j q (by omega) lo (by omega)]
  have pos : ∀ u : Port, 0 < arm u q := by cases q <;> decide +kernel
  have := pos i
  apply Bool.eq_iff_iff.mpr
  simp [sinking,intent,src,pulse]
  unfold contact at *
  omega

theorem lookup :
    line b (intent f x b q) 6 (sample x b q) = f (boardBit b x q) := by
  have range := address_range x b q
  unfold readOffset at range
  have low : q.beginAt ≤ origin x b q := by unfold origin; omega
  have t0 := timing x b q
  have end0 : origin x b q + b.lag 5 6 + q.size ≤ q.release := (separate x b 5 6 q (by decide)).2
  rw [isolates f x b 5 6 q (by decide) (by change q.beginAt ≤ _; omega) (by change _ < q.release; omega)]
  change (!play f (origin x b q) q (sample x b q - b.lag 5 6)) = _
  rw [play,if_pos (by omega),Bool.not_not,← selected x b f q]
  unfold readOffset
  rw [Nat.sub_sub,Nat.add_comm (b.lag 5 6)]

end Pinwheel.Collective.SingleBus
