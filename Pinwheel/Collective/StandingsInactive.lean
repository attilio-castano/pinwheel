import Pinwheel.Collective.StandingsMeter

/-! Disabled ports and former winners never speak again in this program. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}
variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}

def dLeft (g : Group ι) (w : List (Action ι)) (i : ι) :=
  w.length - (play g initial w).detectorHits i

def rLeft (g : Group ι) (w : List (Action ι)) (i : ι) :=
  w.length - (play g initial w).relayHits i

def Frozen (g : Group ι) (i : ι) (w : List (Action ι)) :=
  ∀ s, Early s i → Early (play g s w).finish i ∧ cost g s w i = 0 ∧
    (play g s w).detectorHits i = w.length ∧ (play g s w).relayHits i = 0

theorem earlyOff (h : Early s i) : off (s i) = true := by
  rcases h with e|e <;> simp [off,e]

theorem stays (h : Early s i) (a : u.keep.left = true) : Early (next g u s) i := by
  unfold Early next
  rcases h with e|e <;> cases b : (vote g u s).left <;> simp [Duplex.update,e,a,b]

theorem freeze (h : ∀ u ∈ w, u.keep.left = true) : Frozen g i w := by
  induction w
  · intro s e
    exact ⟨e,rfl,rfl,rfl⟩
  rename_i u w ih
  intro s e
  have l := stays (g:=g) e (h u List.mem_cons_self)
  obtain ⟨f,z,d,r⟩ := ih (fun v b => h v (List.mem_cons_of_mem _ b)) _ l
  simp [play,cost,payD,payR,offers,Duplex.state,quietAt,earlyOff e,earlyOff l,z,r,d,f,Nat.add_comm]

theorem inactive : Frozen g i (body c rs) := by
  apply freeze
  intro u h
  simp [body,roundSlots,scan] at h
  obtain ⟨xs,_,(⟨p,_,rfl⟩|rfl)⟩ := h <;> rfl

theorem inactiveDates (hi : Member g c i) (no : a i = false) :
    dLeft g (tape c a rs) i = 0 ∧ rLeft g (tape c a rs) i = (tape c a rs).length-1 := by
  have e : Early (enter g c a) i := by simp [enter,Early,start hi,no]
  obtain ⟨_,_,d,r⟩ := inactive (g:=g) (rs:=rs) (c:=c) _ e
  unfold enter at d r e
  simp only [dLeft,rLeft,tape,List.length_cons,play,payR,payD,earlyOff e,d,r]
  simp [show (offers (load c a) initial i != .silent).toNat = 1 from rfl] <;> omega

theorem positive (hi : Member g c i) (yes : a i = true) :
    0 < dLeft g (tape c a rs) i := by
  have h := (Duplex.price g (enter g c a) (body c rs) i).2
  unfold enter at h
  simp only [dLeft,tape,List.length_cons,play,payD]
  have e : (off (next g (load c a) initial i)).toNat = 0 := by rw [start hi,yes]; rfl
  rw [e]
  omega

theorem onBoard (hi : Member g c i) :
    0 < dLeft g (tape c a rs) i ↔ a i = true := by
  constructor
  · intro h
    cases y : a i
    · rw [(inactiveDates hi y).1] at h
      omega
    · rfl
  · exact positive hi

theorem balance :
    rLeft g (tape c a rs) i + dLeft g (tape c a rs) i +
      (off ((future g c (enter g c a) rs).finish i)).toNat =
    (tape c a rs).length + cost g (enter g c a) (body c rs) i := by
  have e : cost g initial (tape c a rs) i = cost g (enter g c a) (body c rs) i := by
    simp only [tape,cost,show quietAt (load c a) initial i = 0 from rfl,Nat.zero_add,enter]
  rw [←e]
  exact readCost g _ _

end Pinwheel.Collective.Standings
