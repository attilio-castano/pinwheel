import Pinwheel.Collective.SingleBusTime

/-! A time interval reserved on the shared bus. Only five of the six
emitters send short events. The table occupies the whole last interval. -/
namespace Pinwheel.Collective.SingleBus

def arm (i : Port) : Nat :=
  match i.val with
  | 0 => 256
  | 1 => 280
  | 2 => 336
  | 3 => 448
  | 4 => 672
  | _ => 904

def endAt (i : Port) := if i.val < 5 then arm (i+1) else 2480

def length (i : Port) := if i.val < 5 then 4 else 896

def lead (x : Address) (b : Board) (i : Port) : Nat :=
  match i.val with
  | 0 => 256 + 14 * (x.val % 2)
  | 1 => 280 + 14 * (x.val % 4) + b.lag 0 1
  | 2 => 336 + 14 * (x.val % 8) + b.lag 0 1 + b.lag 1 2
  | 3 => 448 + 14 * (x.val % 16) + b.lag 0 1 + b.lag 1 2 + b.lag 2 3
  | 4 => marker x
  | _ => origin x b

def contact (x : Address) (b : Board) (i j : Port) := lead x b i + b.lag i j

abbrev Wire := Nat → Bool
abbrev Outputs := Port → Wire

def pulse (u t : Nat) := decide (u ≤ t ∧ t < u+4)

def play (f : Table) (u t : Nat) :=
  if u ≤ t ∧ t < u+896 then !cell f (t-u) else false

def intent (f : Table) (x : Address) (b : Board) (i : Port) : Wire :=
  if i.val < 5 then pulse (lead x b i) else
  if i.val = 5 then play f (origin x b) else fun _ => false

def sinking (b : Board) (v : Outputs) (i j : Port) (t : Nat) :=
  v i (t - b.lag i j)

def line (b : Board) (v : Outputs) (j : Port) (t : Nat) :=
  !(List.finRange 6).any (fun i => sinking b v i.castSucc j t)

variable (f : Table) (x : Address) (b : Board) (i j : Port)

theorem ordered : ∀ a c : Port, a.val < c.val → c.val ≤ 5 → endAt a ≤ arm c := by
  decide +kernel

theorem short : ∀ a : Port, a.val ≤ 5 → arm a < endAt a ∧ endAt a ≤ 2480 := by
  decide +kernel

theorem steps : ∀ y : Address, ∀ k : Fin 4,
    y.val % 2^(k.val+1) = y.val % 2^k.val + 2^k.val * digit y k.val := by
  decide +kernel

theorem separate (src : i.val ≤ 5) :
    arm i ≤ lead x b i ∧ contact x b i j + length i ≤ endAt i := by
  have lag := b.bound i j
  have a := b.bound 0 1
  have c := b.bound 1 2
  have d := b.bound 2 3
  have r := b.room.1
  have m := (address x).1
  have e : digit x 4 < 2 := Nat.mod_lt _ (by decide)
  have cases : ∀ u : Port, u.val ≤ 5 → u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by decide +kernel
  rcases cases i src with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [lead,contact,endAt,arm,length,marker,origin,
    show (3 : Port).val = 3 from rfl,show (4 : Port).val = 4 from rfl,
    show (5 : Port).val = 5 from rfl] at *
  all_goals (try split at lag) <;> omega

theorem occupied {t : Nat} (src : i.val ≤ 5)
    (low : sinking b (intent f x b) i j t) :
    arm i ≤ t ∧ t < endAt i := by
  have h := separate x b i j src
  unfold contact at h
  have nonzero : ∀ u : Port, 0 < arm u := by decide +kernel
  have pos := nonzero i
  by_cases first : i.val < 5
  · simp [sinking,intent,first,pulse,length] at low h
    omega
  have e : i = 5 := Fin.ext (by change i.val = 5; omega)
  subst i
  change 904 ≤ t ∧ t < 2480
  change 904 ≤ origin x b ∧ origin x b + b.lag 5 j + 896 ≤ 2480 at h
  change play f (origin x b) (t-b.lag 5 j) at low
  unfold play at low
  split at low <;> simp_all only [Bool.false_eq_true]
  omega

theorem isolates {t : Nat} (src : i.val ≤ 5)
    (lo : arm i ≤ t) (hi : t < endAt i) :
    line b (intent f x b) j t = !sinking b (intent f x b) i j t := by
  unfold line
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k,_,h⟩
    have w : k.castSucc.val ≤ 5 := Nat.le_of_lt_succ k.isLt
    have hit := occupied f x b k.castSucc j w h
    have e : k.castSucc = i := by
      apply Fin.ext
      rcases Nat.lt_trichotomy k.castSucc.val i.val with l|l|l
      · have := ordered _ _ l src
        omega
      · exact l
      have := ordered _ _ l w
      omega
    rwa [e] at h
  intro h
  exact ⟨⟨i.val,by omega⟩,List.mem_finRange _,h⟩

theorem first {t : Nat} (src : i.val < 5) (lo : arm i ≤ t) (hi : t ≤ contact x b i j) :
    line b (intent f x b) j t = decide (t < contact x b i j) := by
  have h := separate x b i j (by omega)
  rw [length,if_pos src] at h
  rw [isolates f x b i j (by omega) lo (by omega)]
  have pos : ∀ u : Port, 0 < arm u := by decide +kernel
  have := pos i
  apply Bool.eq_iff_iff.mpr
  simp [sinking,intent,src,pulse]
  unfold contact at *
  omega

theorem lookup :
    line b (intent f x b) 6 (sample x b) = f (boardBit b x) := by
  have range := address_range x b
  unfold readOffset at range
  have low : 904 ≤ origin x b := by unfold origin; omega
  have t0 := timing x b
  have end0 : origin x b + b.lag 5 6 + 896 ≤ 2480 := (separate x b 5 6 (by decide)).2
  rw [isolates f x b 5 6 (by decide) (by change 904 ≤ _; omega) (by change _ < 2480; omega)]
  change (!play f (origin x b) (sample x b - b.lag 5 6)) = _
  rw [play,if_pos (by omega),Bool.not_not,← selected x b f]
  unfold readOffset
  rw [Nat.sub_sub,Nat.add_comm (b.lag 5 6)]

end Pinwheel.Collective.SingleBus
