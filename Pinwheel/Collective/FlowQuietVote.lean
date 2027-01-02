import Pinwheel.Collective.FlowQuietDial
import Pinwheel.Collective.FlowReturnProblem

/-! A silent interval between START and export. One seven-tick
pulse per job carries a decision in its time. A copy on a private
wire can inhibit another job. State t precedes edge t. -/
namespace Pinwheel.Collective.Flow.Quiet

open Admit Return Line

def pulse (i u : Nat) (d : Lag) (t : Nat) :=
  During t (slot i - 11 + u + d.val) 7

variable {i j u t : Nat} {d : Lag}

theorem aperture (p : Position u) (h : t ≤ 2) :
    pulse i u d (slot j + t) ↔ i = j ∧ u = 9 := by
  unfold Position at p
  unfold pulse During slot
  omega

/-- Keep the logical decision independent of the exact in-range delay. -/
inductive Arrival where
  | within (d : Lag)
  | outside (d : Fin 2)

def Arrival.delay : Arrival → Tap
  | .within d => ⟨d.val,by omega⟩
  | .outside d => ⟨3+d.val,by omega⟩

def Arrival.live : Arrival → Bool
  | .within _ => true
  | .outside _ => false

theorem Arrival.fast (a : Arrival) : a.live ↔ a.delay.val ≤ 2 := by
  cases a <;> simp [live,delay] <;> omega

/-- At most one conflict feeding each date. Taps include echoes
from the listener and other dates, even from future participants. -/
structure Route (e : Graph) where
  hear : Nat → Bool
  prev : Nat → Nat
  hit : ∀ j < 6, ∀ i < 6, e j i → i < j ∧ hear j ∧ i = prev j
  dial : Settings
  lag : Nat → Nat → Arrival
  out : Nat → Lag

def Route.left (v : Settings) (f : Nat → Nat → Arrival) (g : Nat → Lag) : Route Edit.left :=
  ⟨fun j => decide (4 ≤ j), fun j => if j = 4 then 2 else 4, by
    simp [Edit.left]; grind, v, f, g⟩

def Route.right (v : Settings) (f : Nat → Nat → Arrival) (g : Nat → Lag) : Route Edit.right :=
  ⟨fun j => decide (1 ≤ j), fun j => j-1, by
    simp [Edit.right]; omega, v, f, g⟩

variable {e : Graph} (r : Route e) (x : Request)

def Route.date (j : Nat) := (r.dial j).atSlot j
def Route.start (j : Nat) := (r.dial j).first j

def Route.reads (j i : Nat) :=
  r.hear j && e (r.date j) i && (r.lag i j).live

/-- A rule can deny a request in two ways. It can require another
job to have been requested, or it can conflict with its grant.
The original requests, not the filtered ones, feed the first test. -/
def Route.edge (j i : Nat) :=
  r.reads j i && (r.dial j).what == .grant

def Route.allow (j : Nat) :=
  x j && !((r.dial j).what == .skip &&
    (List.range 6).any (fun i => r.reads j i && !x i))

def grants := greedy r.edge (r.allow x) 6

def lost (j : Nat) := 5 + min 2 (r.lag (r.prev (r.date j)) j).delay.val

def wait (j : Nat) := if j ∈ grants r x then 0 else lost r j

def pos (j : Nat) := if x j then 9 + wait r x j else 0

def busy (j t : Nat) := r.hear j ∧ ∃ i < 6, ∃ k < 6, e k i ∧
  arrives k (pos r x i) (r.lag i j).delay.val t

def offered (t : Nat) := ∃ i < 6, pulse (i+1) (pos r x i) (r.out i) t

theorem valid : Position (pos r x i) := by
  unfold Position pos wait lost
  split <;> try split
  all_goals omega

theorem rule : Maximal r.edge (r.allow x) 6 (grants r x) := by
  exact maximal _ _ _

theorem onTime : pos r x i = 9 ↔ i ∈ grants r x := by
  by_cases h : i ∈ grants r x
  · have req := (Bool.and_eq_true _ _).mp ((rule r x i).mp h).2.1
    simp [pos,wait,h,req.1]
  simp [pos,wait,h,lost]
  split <;> omega

theorem absent : pos r x i = 0 ↔ x i = false := by
  unfold pos
  split <;> simp_all

theorem vote (a : t ≤ 2) :
    offered r x (slot (j+1) + t) ↔ j ∈ grants r x := by
  simp only [offered,aperture (valid r x) a,onTime,Nat.succ.injEq]
  exact ⟨fun ⟨i,_,h,v⟩ => h ▸ v, fun v => ⟨j,((rule r x j).mp v).1,rfl,v⟩⟩

theorem short (h : j < 6) : r.date j < 6 ∧ r.date j ≤ j := by
  unfold Route.date Dial.atSlot
  omega

theorem hears (h : j < 6) : busy r x j (r.start j) ↔
    ∃ i < 6, r.reads j i ∧ (r.dial j).what.reject (pos r x i) := by
  simp only [busy,Route.start,Dial.test _ (valid r x),Route.reads,Bool.and_eq_true,
    Arrival.fast,Route.date]
  constructor
  · rintro ⟨yes,i,hi,_,_,edge,rfl,fast,v⟩
    exact ⟨i,hi,⟨⟨yes,edge⟩,fast⟩,v⟩
  rintro ⟨i,hi,⟨⟨yes,edge⟩,fast⟩,v⟩
  exact ⟨yes,i,hi,_,(short r h).1,edge,rfl,fast,v⟩

theorem accepted (h : j < 6) :
    j ∈ grants r x ↔ x j ∧ ¬busy r x j (r.start j) := by
  rw [hears r x h,rule r x j]
  simp only [Probe.reject,onTime,absent,Route.allow,Route.edge,Bool.and_eq_true,
    Bool.not_eq_true',beq_iff_eq,Bool.and_eq_false_imp,List.any_eq_false,List.mem_range,beq_eq_false_iff_ne]
  constructor
  · rintro ⟨_,⟨req,needs⟩,veto⟩
    refine ⟨req,?_⟩
    rintro ⟨i,hi,wire,⟨g,won⟩|⟨s,no⟩⟩
    · obtain ⟨lim,prev⟩ := short r h
      have edge := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp wire).1).2
      exact veto i won (Nat.lt_of_lt_of_le (r.hit _ lim i hi edge).1 prev) wire g
    exact needs s i hi ⟨wire,no⟩
  rintro ⟨req,free⟩
  refine ⟨h,⟨req,?_⟩,?_⟩
  · rintro s i hi ⟨wire,no⟩
    exact free ⟨i,hi,wire,Or.inr ⟨s,no⟩⟩
  intro i won lt wire g
  exact free ⟨i,by omega,wire,Or.inl ⟨g,won⟩⟩

theorem occupied (h : j < 6) (req : x j) (no : j ∉ grants r x) (u0 : t < 8) :
    busy r x j (r.start j + t) ↔ t < lost r j := by
  have first : busy r x j (r.start j) := Classical.byContradiction
    (fun silent => no ((accepted r x h).mpr ⟨req,silent⟩))
  rw [hears r x h] at first
  obtain ⟨i,hi,link,reject⟩ := first
  simp only [Route.reads,Bool.and_eq_true,Arrival.fast] at link
  obtain ⟨⟨yes,edge⟩,fast⟩ := link
  have lim := (short r h).1
  have eq := (r.hit _ lim i hi edge).2.2
  unfold lost
  rw [← eq,Nat.min_eq_right fast,← (r.dial j).occupied (i:=r.date j) rfl fast reject]
  constructor
  · rintro ⟨_,m,hm,k,_,other,p⟩
    have k0 : k = r.date j := (r.dial j).isolated (valid r x) u0 p
    subst k
    have m0 := (r.hit _ lim m hm other).2.2.trans eq.symm
    subst m
    exact p
  intro p
  exact ⟨yes,i,hi,_,lim,edge,p⟩

/-- A guard with a finite number of raw samples. -/
structure Hit (P : Nat → Prop) (s n t : Nat) : Prop where
  starts : s ≤ t
  within : t < s+n
  accepts : P t
  earlier : ∀ k, s ≤ k → k < t → ¬P k

theorem guard (h : j < 6) (req : x j) :
    Hit (fun t => ¬ busy r x j t) (r.start j) 8 (r.start j + wait r x j) := by
  by_cases v : j ∈ grants r x
  · simp only [wait,if_pos v,Nat.add_zero]
    exact ⟨Nat.le_refl _,by omega,((accepted r x h).mp v).2,by intros; omega⟩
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
