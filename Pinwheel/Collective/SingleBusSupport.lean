import Pinwheel.Collective.SingleBusCalendar

/-! Determine which physical connections a table program needs.
Fix the programming and the observations, then vary the topology. -/
namespace Pinwheel.Collective.SingleBus

abbrev Reach := Port → Port → Bool

/-- Each sender matters at one destination. Only ports 0–5 send. -/
def receiver (i : Port) : Port :=
  if i.val < 3 then i+1 else if i.val = 3 then 5 else 6

def Keeps (path : Reach) := ∀ i : Port, i.val ≤ 5 → path i (receiver i)

/-- Exact observations made by one program on its first input.
Unconstrained times, and the entire other input, may change. -/
structure Reads (f : Table) (x : Address) (b : Board) (q : Pitch)
    (j : Port) (seen : Wire) : Prop where
  waitFor : ∀ i : Port, i.val < 5 → receiver i = j → ∀ t,
    arm i q ≤ t → t ≤ contact x b i j q → seen t = decide (t < contact x b i j q)
  value : j = 6 → seen (sample x b q) = f (boardBit b x q)

def observe (path : Reach) (b : Board) (v : Outputs) (j : Port) (t : Nat) :=
  !(List.finRange 7).any (fun i => path i j && sinking b v i j t)

variable (f : Table) (x : Address) (b : Board) (q : Pitch) (path : Reach) (i j : Port)

theorem fullReads :
    Reads f x b q j (line b (intent f x b q) j) := by
  refine ⟨fun k src _ _ lo hi => first f x b k j q src lo hi,?_⟩
  rintro rfl
  exact lookup f x b q

theorem overlap {t : Nat} {k : Port} (time : arm i q ≤ t) (end0 : t < endAt i q)
    (src : i.val ≤ 5) (on0 : sinking b (intent f x b q) k j t) : k = i := by
  have active : k.val ≤ 5 := by
    apply Nat.le_of_not_lt
    intro l
    simp [sinking,intent,show ¬k.val < 5 by omega,show k.val ≠ 5 by omega] at on0
  have hit := occupied f x b k j q active on0
  apply Fin.ext
  rcases Nat.lt_trichotomy k.val i.val with l|l|l
  · have := ordered q _ _ l src; omega
  · exact l
  have := ordered q _ _ l active
  omega

theorem projection {t : Nat} (src : i.val ≤ 5) (lo : arm i q ≤ t) (hi : t < endAt i q) :
    observe path b (intent f x b q) j t =
    (!path i j || line b (intent f x b q) j t) := by
  rw [observe,isolates f x b i j q src lo hi,← Bool.not_and]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨k,_,edge,hit⟩
    obtain rfl := overlap f x b q i j lo hi src hit
    exact ⟨edge,hit⟩
  exact fun h => ⟨i,List.mem_finRange _,h⟩

theorem onPulse {t : Nat} (src : i.val < 5)
    (lo : arm i q ≤ t) (hi : t ≤ contact x b i j q) :
    observe path b (intent f x b q) j t = (!path i j || decide (t < contact x b i j q)) := by
  have h := separate x b i j q (by omega)
  rw [length,if_pos src] at h
  rw [projection f x b q path i j (by omega) lo (by omega),first f x b i j q src lo hi]

theorem onData :
    observe path b (intent f x b q) 6 (sample x b q) =
    (!path 5 6 || f (boardBit b x q)) := by
  have room := address_range x b q
  unfold readOffset at room
  have h := separate x b 5 6 q (by decide)
  have eq := timing x b q
  change q.beginAt ≤ origin x b q ∧ origin x b q + b.lag 5 6 + q.size ≤ q.release at h
  rw [projection f x b q path 5 6 (by decide) (by change q.beginAt ≤ _; omega)
    (by change _ < q.release; omega),lookup]

theorem preserved (ok : Keeps path) :
    Reads f x b q j (observe path b (intent f x b q) j) := by
  constructor
  · rintro k lt rfl t lo hi
    rw [onPulse f x b q path k (receiver k) lt lo hi,ok k (by omega)]
    simp
  rintro rfl
  have e : path 5 6 := ok 5 (by decide)
  simp only [onData,e,Bool.not_true,Bool.false_or]

theorem essential :
    Keeps path ↔ ∀ g j, Reads g x b q j (observe path b (intent g x b q) j) := by
  constructor
  · exact fun ok g j => preserved g x b q path j ok
  intro all k src
  let g : Table := fun _ => false
  by_cases short : k.val < 5
  · let dst := receiver k
    have ready := (separate x b k dst q src).1
    have lo : arm k q ≤ contact x b k dst q := Nat.le_trans ready (Nat.le_add_right _ _)
    have read := (all g dst).waitFor k short rfl _ lo (Nat.le_refl _)
    rw [onPulse g x b q path k dst short lo (Nat.le_refl _)] at read
    simpa [dst] using read
  have e : k = 5 := Fin.ext (by change k.val = 5; omega)
  subst k
  have read := (all g 6).value rfl
  rw [onData] at read
  change path 5 6 = true
  simpa [g] using read

end Pinwheel.Collective.SingleBus
