import Pinwheel.Collective.PoolingAttain

/-! Unreduced offers preserve the first success, not only existence.
Use the same paired thresholds as the optimal passive code. -/
namespace Pinwheel.Collective.Options

open Classical Pooling

variable {n k m : Nat} {i : Fin n} {b : Fin k} {a : Fin m}
variable {p : Sheet n k m → Prop} {s : Sheet n k m}

def feasible (s : Sheet n k m) (i : Fin n) :=
  ∀ b, need s i b → ∃ a, allow s i b a

noncomputable def mergeAll (p : Sheet n k m → Prop) :=
  pack (fun i b => ∀ u, p u → need u i b) (fun i b a => ∀ u, p u → allow u i b a)

noncomputable def send (first : Fin n → Fin k → Fin m) (s : Sheet n k m) (point : Point n k m) :=
  if point.2.2 = first point.1 point.2.1 then
    level (need s point.1 point.2.1) (allow s point.1 point.2.1 point.2.2)
  else bit (allow s point.1 point.2.1 point.2.2)

variable (first : Fin n → Fin k → Fin m)

theorem mergeAll.need : Pooling.need (mergeAll p) i b ↔ ∀ u, p u → Pooling.need u i b := by
  simp only [Pooling.need,mergeAll,pack]
  grind

theorem mergeAll.allow : Pooling.allow (mergeAll p) i b a ↔ ∀ u, p u → Pooling.allow u i b a := by
  unfold mergeAll Pooling.allow pack
  simp only
  split
  · rfl
  rename_i no
  exact ⟨fun h => False.elim h,fun all => False.elim (no (fun x hit => allow.need a (all x hit)))⟩

theorem send.early :
    Read (send first) p (i,b,a) (height first (i,b,a)) ↔ allow (mergeAll p) i b a := by
  rw [mergeAll.allow]
  unfold Read
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  simp only [send,height,level,bit]
  grind

theorem send.late : Read (send first) p (i,b,first i b) 1 ↔ need (mergeAll p) i b := by
  rw [mergeAll.need]
  unfold Read
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  have sub : allow s i b (first i b) → need s i b := allow.need _
  simp only [send,level,bit,if_true]
  grind

def returnLow (p : Sheet n k m → Prop) (z : Prop) (i : Fin n) (b : Fin k) :=
  Read (send first) p (i,b,first i b) 1 ∧
    ¬(z ∨ ∃ a, Read (send first) p (i,b,a) (height first (i,b,a)))

def next (p : Sheet n k m → Prop) (z : Prop) (i : Fin n) :=
  ¬∃ b, returnLow first p z i b

noncomputable def choose (p : Sheet n k 2 → Prop) (i : Fin n) (b : Fin k) : Fin 2 :=
  if Read (send (fun _ _ => 0)) p (i,b,1) 1 then 1 else 0

theorem next.eq (p : Sheet n k m → Prop) (z : Prop) (i : Fin n) :
    next first p z i ↔ z ∨ feasible (mergeAll p) i := by
  simp only [next,returnLow,send.late,send.early,feasible]
  grind

theorem choose.valid {p : Sheet n k 2 → Prop} (yes : feasible (mergeAll p) i)
    (demand : ∀ x, p x → need x i b) : ∀ x, p x → allow x i b (choose p i b) := by
  have hit : Read (send (fun _ _ => 0)) p (i,b,1) 1 ↔ allow (mergeAll p) i b 1 :=
    send.early (fun _ _ => 0)
  rw [←mergeAll.allow]
  obtain ⟨a,on⟩ := yes b (mergeAll.need.mpr demand)
  unfold choose
  split
  · exact hit.mp (by assumption)
  rename_i off
  have no := mt hit.mpr off
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl|rfl
  · exact on
  contradiction

end Pinwheel.Collective.Options
