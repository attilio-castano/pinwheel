import Pinwheel.Collective.FlowReturnEdit

/-! A silent interval between START and export. One seven-tick
pulse per job carries a decision in its time. A copy on a private
wire can inhibit another job. State t precedes edge t. -/
namespace Pinwheel.Collective.Flow.Quiet

open Admit Return Line

abbrev Lag := Fin 3

def slot (i : Nat) := 256 + 36*i

def During (t a w : Nat) := a ≤ t ∧ t < a+w

/-- Position 0 for a skipped stream, 9 for an immediate match,
14 through 16 after a losing wait. -/
def Position (u : Nat) := u = 0 ∨ u = 9 ∨ 14 ≤ u ∧ u ≤ 16

def pulse (i u : Nat) (d : Lag) (t : Nat) :=
  During t (slot i - 11 + u + d.val) 7

variable {i j u t : Nat} {d : Lag}

theorem aperture (p : Position u) (h : t ≤ 2) :
    pulse i u d (slot j + t) ↔ i = j ∧ u = 9 := by
  unfold Position at p
  unfold pulse During slot
  omega

theorem width (p : Position u) (h : t < 8) :
    pulse i u d (slot j + t) → i = j := by
  unfold Position at p
  unfold pulse During slot
  omega

theorem endGrant : pulse i 9 d (slot i + t) ↔ t < 5 + d.val := by
  unfold pulse During slot
  omega

/-- At most one conflict feeding each date. Taps include echoes
from the listener and other dates, even from future participants. -/
structure Route (e : Graph) where
  hear : Nat → Bool
  prev : Nat → Nat
  hit : ∀ j < 6, ∀ i < 6, e j i → i < j ∧ hear j ∧ i = prev j
  lag : Nat → Nat → Lag
  out : Nat → Lag

def Route.left (f : Nat → Nat → Lag) (g : Nat → Lag) : Route Edit.left :=
  ⟨fun j => decide (4 ≤ j), fun j => if j = 4 then 2 else 4, by
    simp [Edit.left]; grind, f, g⟩

def Route.right (f : Nat → Nat → Lag) (g : Nat → Lag) : Route Edit.right :=
  ⟨fun j => decide (1 ≤ j), fun j => j-1, by
    simp [Edit.right]; omega, f, g⟩

variable {e : Graph} (r : Route e) (x : Request)

def lost (j : Nat) := 5 + (r.lag (r.prev j) j).val

def wait (j : Nat) := if j ∈ greedy e x 6 then 0 else lost r j

def pos (j : Nat) := if x j then 9 + wait r x j else 0

def busy (j t : Nat) := r.hear j ∧ ∃ i < 6, ∃ k < 6, e k i ∧
  pulse k (pos r x i) (r.lag i j) t

def offered (t : Nat) := ∃ i < 6, pulse (i+1) (pos r x i) (r.out i) t

theorem valid : Position (pos r x i) := by
  unfold Position pos wait lost
  split <;> try split
  all_goals omega

theorem onTime : pos r x i = 9 ↔ i ∈ greedy e x 6 := by
  by_cases h : i ∈ greedy e x 6
  · simp [pos,wait,h,((maximal e x 6 i).mp h).2.1]
  simp [pos,wait,h,lost]
  split <;> omega

theorem vote (a : t ≤ 2) :
    offered r x (slot (j+1) + t) ↔ j ∈ greedy e x 6 := by
  simp only [offered,aperture (valid r x) a,onTime,Nat.succ.injEq]
  exact ⟨fun ⟨i,_,h,v⟩ => h ▸ v, fun v => ⟨j,((maximal e x 6 j).mp v).1,rfl,v⟩⟩

theorem immediate (v : j ∈ greedy e x 6) : ¬ busy r x j (slot j) := by
  rintro ⟨_,i,hi,k,hk,edge,y⟩
  obtain ⟨rfl,u⟩ := (aperture (valid r x) (show 0 ≤ 2 by decide)).mp y
  have h := ((maximal e x 6 k).mp v).2.2 i ((onTime r x).mp u) (r.hit k hk i hi edge).1
  simp [edge] at h

theorem blocked_by (h : j < 6) (req : x j) (no : j ∉ greedy e x 6) :
    ∃ i ∈ greedy e x 6, e j i := by
  apply Classical.byContradiction
  intro absent
  apply no
  refine (maximal e x 6 j).mpr ⟨h,req,?_⟩
  intro i a _
  cases m : e j i
  · rfl
  exact False.elim (absent ⟨i,a,m⟩)

theorem occupied (h : j < 6) (req : x j) (no : j ∉ greedy e x 6) (u0 : t < 8) :
    busy r x j (slot j + t) ↔ t < lost r j := by
  obtain ⟨i,v,b⟩ := blocked_by x h req no
  have hi := ((maximal e x 6 i).mp v).1
  obtain ⟨_,hear,eq⟩ := r.hit j h i hi b
  unfold lost
  rw [← eq,← endGrant]
  constructor
  · rintro ⟨_,m,hm,k,_,edge,yes⟩
    have key := width (valid r x) u0 yes
    subst k
    have matchIndex := (r.hit j h m hm edge).2.2.trans eq.symm
    subst m
    rwa [(onTime r x).mpr v] at yes
  intro yes
  exact ⟨hear,i,hi,j,h,b,by rwa [(onTime r x).mpr v]⟩

/-- A guard with a finite number of raw samples. -/
structure Hit (P : Nat → Prop) (s n t : Nat) : Prop where
  starts : s ≤ t
  within : t < s+n
  accepts : P t
  earlier : ∀ k, s ≤ k → k < t → ¬P k

theorem guard (h : j < 6) (req : x j) :
    Hit (fun t => ¬ busy r x j t) (slot j) 8 (slot j + wait r x j) := by
  by_cases v : j ∈ greedy e x 6
  · simp only [wait,if_pos v,Nat.add_zero]
    exact ⟨Nat.le_refl _,by omega,immediate r x v,by intros; omega⟩
  rw [wait,if_neg v]
  have le : lost r j < 8 := by unfold lost; omega
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [occupied r x h req v le]
    exact Nat.lt_irrefl _
  intro k a b no
  apply no
  rw [← Nat.add_sub_of_le a]
  exact (occupied r x h req v (by omega)).mpr (by omega)

/-- Why a single predecessor per target? Combining a winning pulse
with a delayed losing pulse for the same target can cover the entire
guard, even when every tap is legal. -/
theorem overlap (lo : 14 ≤ u) (hi : u ≤ 16) (w : t < 8) :
    pulse j 9 2 (slot j + t) ∨ pulse j u d (slot j + t) := by
  unfold pulse During slot
  change (256+36*j-11+9+2 ≤ _ ∧ _ < 256+36*j-11+9+2+7) ∨ _
  omega

end Pinwheel.Collective.Flow.Quiet
