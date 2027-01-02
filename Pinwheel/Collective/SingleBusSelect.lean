import Pinwheel.Collective.SingleBusClosed

/-! Which inputs can be silently misread if only the marker is one
tick late? A common counterexample works for the entire list.
Choose a schedule once for an allowed domain, before launch. -/
namespace Pinwheel.Collective.SingleBus

def edgeCase : Board :=
  ⟨fun i j => if i = 4 ∧ j = 6 then 3 else 0, by decide +kernel⟩

def exposed (f : Table) (q : Pitch) (xs : List Address) :=
  xs.filter fun x => f (q.slip x) != f x

def Reliable (f : Table) (q : Pitch) (xs : List Address) :=
  ∀ x ∈ xs, ∀ b : Board, Returns f x b (f x) q

def choose (f : Table) (xs : List Address) : Pitch :=
  if (exposed f .tight xs).isEmpty then .tight else
  if (exposed f .plain xs).isEmpty then .plain else .spare

variable (f : Table) (q : Pitch) (xs : List Address) (x : Address)

theorem witness (b : Board) (bad : ¬ Returns f x b (f x) q) :
    ¬ Returns f x edgeCase (f x) q := by
  exact (fails f x edgeCase q).mpr ⟨rfl,rfl,((fails f x b q).mp bad).2.2⟩

theorem danger :
    x ∈ exposed f q xs ↔ x ∈ xs ∧ ¬ Returns f x edgeCase (f x) q := by
  simp [exposed,fails,show edgeCase.lag 4 6 = 3 from rfl,
    show edgeCase.path + edgeCase.lag 5 6 = 0 from rfl]

theorem possibleError :
    x ∈ exposed f q xs ↔ x ∈ xs ∧ ∃ b : Board, ¬ Returns f x b (f x) q := by
  rw [danger]
  exact and_congr_right fun _ => ⟨fun bad => ⟨edgeCase,bad⟩,fun ⟨b,bad⟩ => witness f q x b bad⟩

theorem reliable : Reliable f q xs ↔ (exposed f q xs).isEmpty = true := by
  simp [List.eq_nil_iff_forall_not_mem,possibleError,Reliable]

theorem safe : Reliable f (choose f xs) xs := by
  unfold choose
  split
  · exact (reliable _ _ _).mpr ‹_›
  split
  · exact (reliable _ _ _).mpr ‹_›
  exact fun y _ b => repaired f y b

theorem fastest (ok : Reliable f q xs) :
    let p := choose f xs
    p.size ≤ q.size ∧ p.rxBy ≤ q.rxBy ∧ p.doneBy ≤ q.doneBy ∧ p.release ≤ q.release := by
  rw [reliable] at ok
  dsimp only [choose]
  split <;> first | split | skip
  all_goals cases q <;> first | contradiction | decide

theorem edgeValue :
    Returns f x edgeCase (f x) q ↔ f (q.slip x) = f x := by
  rw [only _ _ _ _ q,boardBit,if_pos (show edgeCase.drift = 13 from rfl),eq_comm]

theorem global : Reliable f .plain (List.finRange 64) ↔ Reliable f .tight (List.finRange 64) := by
  simp [reliable,List.eq_nil_iff_forall_not_mem,danger,edgeValue]
  have shift : ∀ y, Pitch.plain.slip (Pitch.tight.slip y) = Pitch.plain.slip y := by decide +kernel
  have pair : ∀ y, Pitch.plain.slip y = y ∨ Pitch.plain.slip y = Pitch.tight.slip y := by decide +kernel
  constructor
  · intro h y
    rw [← h (Pitch.tight.slip y),shift,h]
  intro h y
  rcases pair y with e|e <;> simp only [e,h]

theorem neverMiddle : choose f (List.finRange 64) ≠ .plain := by
  have eq := global f
  rw [reliable,reliable] at eq
  unfold choose
  split <;> grind

theorem allThree :
    let greater : Table := fun x => decide (x.val%8 > x.val/8)
    choose greater [17] = .tight ∧ choose greater [19] = .plain ∧
    choose greater [18] = .spare ∧ choose greater (List.finRange 64) = .spare := by
  decide +kernel

end Pinwheel.Collective.SingleBus
