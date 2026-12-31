import Pinwheel.Collective.TallyTicks
import Pinwheel.Collective.TallyCapacity
import Pinwheel.Collective.HistogramCost

/-! Lift the exact capacity law from integer prices to two raw guards on one shared trace. -/
namespace Pinwheel.Collective.Tally

open Histogram
open Cycle (hits act)

variable {w : List Mask} {xs : List Slot} {m k g i : Nat}

def select (x : Slot) (b : Mask) := (x.1 && b.1) || (x.2 && b.2)

def raw (w : List Mask) (x : Slot) := waveform (w.map (select x))

def scan (w : List Mask) (xs : List Slot) := xs.flatMap (raw w)

def Recognizes (w : List Mask) (g : Nat) :=
  ∀ xs ys : List Slot, xs.length = g → ys.length = g →
    hits 4 0 (scan w xs) = hits 4 0 (scan w ys) →
    hits 8 0 (scan w xs) = hits 8 0 (scan w ys) → bins xs = bins ys

theorem empty (w : List Mask) :
    C (w.map (select (false,false))) = 0 ∧ Y (w.map (select (false,false))) = 0 := by
  induction w
  · exact ⟨rfl,rfl⟩
  rename_i b w ih
  rw [List.map_cons,show select (false,false) b = false from rfl,falseC,falseY]
  exact ih

theorem scene (w : List Mask) (x : Slot) :
    (hits 4 0 (raw w x) : Int) = dot (bill X w + bill Y w) (bin x) ∧
    (hits 8 0 (raw w x) : Int) = dot (bill Y w) (bin x) := by
  unfold raw
  rw [(four _).1,(eight _).1]
  have add (x y : Four) : x+y = ⟨x.h+y.h,x.b+y.b,x.a+y.a,x.z+y.z⟩ := rfl
  rw [add]
  obtain ⟨a,b⟩ := x
  have aonly : select (true,false) = Prod.fst := by funext x; simp [select]
  have bonly : select (false,true) = Prod.snd := by funext x; simp [select]
  have both : select (true,true) = join Prod.fst Prod.snd := by funext x; simp [select,join]
  cases a <;> cases b <;> simp [bill,bin,dot,X,aonly,bonly,both,(empty w).1,(empty w).2]

theorem accumulated (w : List Mask) (xs : List Slot) :
    (hits 4 0 (scan w xs) : Int) = dot (bill X w + bill Y w) (bins xs) ∧
    (hits 8 0 (scan w xs) : Int) = dot (bill Y w) (bins xs) ∧
    act 4 (scan w xs) 0 = 0 ∧ act 8 (scan w xs) 0 = 0 ∧
    (scan w xs).length = 4*(w.length+1)*xs.length := by
  induction xs
  · simp [scan,hits,bins,show (0 : Four) = ⟨0,0,0,0⟩ from rfl,dot]
  rename_i x xs ih
  have u : act 4 (raw w x) 0 = 0 := (four _).2
  have v : act 8 (raw w x) 0 = 0 := (eight _).2
  have len : (raw w x).length = 4*(w.length+1) := by rw [raw,waveLength,List.length_map]
  obtain ⟨c,e,a,b,t⟩ := ih
  rw [show scan w (x::xs) = raw w x ++ scan w xs from rfl,bins]
  simp only [Cycle.hits_append,Cycle.append,u,v,Int.natCast_add,(scene w x).1,(scene w x).2,
    dot_add,c,e,a,b,List.length_append,List.length_cons,len,t,Nat.mul_succ]
  exact ⟨trivial,trivial,trivial,trivial,Nat.add_comm ..⟩

theorem exactRaw : Recognizes w g ↔ Good w g := by
  have eq (xs ys : List Slot) (p : Nat) : hits p 0 (scan w xs) = hits p 0 (scan w ys) ↔
      (hits p 0 (scan w xs) : Int) = hits p 0 (scan w ys) := by omega
  unfold Recognizes Good Unique
  simp only [eq,(accumulated _ _).1,(accumulated _ _).2.1]
  constructor
  · intro ok a b u v
    obtain ⟨x,h,rfl⟩ := scheduleOf u
    obtain ⟨y,k,rfl⟩ := scheduleOf v
    exact ok x y h k
  intro ok x y u v
  exact ok _ _ (u ▸ census x) (v ▸ census y)

theorem rawCapacity (g : Nat) :
    (∃ w, (w.length+1)*g ≤ 65535 ∧ Recognizes w g) ↔ g ≤ 1008 := by
  rw [← tx]
  simp only [exactRaw,Possible]
  constructor
  · rintro ⟨w,len,ok⟩
    exact ⟨_,len,w,rfl,ok⟩
  rintro ⟨k,len,w,rfl,ok⟩
  exact ⟨w,len,ok⟩

end Pinwheel.Collective.Tally
