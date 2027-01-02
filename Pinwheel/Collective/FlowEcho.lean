import Pinwheel.Collective.FlowSilence

/-! Record the whole A transcript and both costs of the helper. Exactly
one slot has a pulse. Exactly one detector opportunity goes unused. -/
namespace Pinwheel.Collective.Flow.Silence

open Duplex
open Screen (Mask everybody nobody enroll seen)

variable {ι : Type} {g : List ι} {x m f : Mask ι} {p : Hold}
  {d : Date ι} {l : List (Date ι)} {w : List (Action (Option ι))}

structure Receipt (ι : Type) where
  finish : Pool (Option ι)
  bits : List Bool
  relay : Nat
  detector : Nat

def project (r : Report (Option ι)) : Receipt ι :=
  ⟨r.finish,r.words.map Pair.left,r.offers none,r.holds none⟩

def observe (g : List ι) (x : Mask ι) (p : Hold) (w : List (Action (Option ι))) :=
  project (run (group g) (state x p) w)

def push (b c : Bool) (r : Receipt ι) : Receipt ι :=
  ⟨r.finish,b::r.bits,b.toNat+r.relay,c.toNat+r.detector⟩

theorem no (h : accepts g x d = false) :
    observe g x .late (call m d::w) = push false true (observe g x .late w) := by
  rw [observe,run,missed h,answer]
  rfl

theorem yes (h : accepts g x d = true) :
    observe g x .late (call m d::w) = push false false (observe g x .ready w) := by
  rw [observe,run,wakes h,answer]
  rfl

theorem fire :
    observe g x .ready (call m d::w) = push true true (observe g (keep x m) .early w) := by
  rw [observe,run,writes,answer]
  rfl

theorem rest :
    observe g x .early (call m d::w) = push false true (observe g x .early w) := by
  rw [observe,run,still,answer]
  rfl

theorem spent :
    observe g x .early (scan f m l) =
      ⟨state x .early,List.replicate (l.length+2) false,0,l.length+2⟩ := by
  induction l generalizing m
  · rw [scan,rest,rest]; rfl
  rename_i d l ih
  rw [scan,rest,ih]
  simp [push,List.replicate_succ,Nat.add_comm 1]

theorem ready :
    observe g x .ready (scan f m l) =
      ⟨state (keep x m) .early,true::List.replicate (l.length+1) false,1,l.length+2⟩ := by
  cases l
  · rw [scan,fire,rest]; rfl
  rw [scan,fire,spent]
  simp [push,Nat.add_comm 1]

theorem armed :
    observe g x .late (scan f m l) =
      ⟨state (keep x (pick g x f l)) .early,
       List.replicate (index g x l+1) false ++ true::List.replicate (l.length-index g x l) false,
       1,l.length+1⟩ := by
  induction l generalizing m
  · rw [scan,yes open_end,fire]; rfl
  rename_i d l ih
  rw [scan,tick,chosen]
  cases h : accepts g x d
  · rw [no h,ih]; simp [push,List.replicate_succ,Nat.add_comm 1]
  rw [yes h,ready]
  simp [push,List.replicate_succ]

theorem deliver :
    Moves (group g) (state x .late) (scan f m l)
      (state (keep x (pick g x f l)) .early) := by
  apply ordered_move valid
  exact congrArg Receipt.finish (armed (g:=g) (x:=x) (f:=f) (m:=m) (l:=l))

theorem position {i j n : Nat} (a : i ≤ n) (b : j ≤ n) :
    (List.replicate (i+1) false ++ true::List.replicate (n-i) false)[j+1]? = some (j == i) := by
  by_cases e : j < i
  · rw [List.getElem?_append_left (by simpa), List.getElem?_replicate]
    simp [e,Nat.ne_of_lt e]
  rw [List.getElem?_append_right (by simp; omega),List.length_replicate]
  by_cases d : j = i
  · simp [d]
  rw [show j+1-(i+1) = j-i-1+1 from by omega, List.getElem?_cons_succ,List.getElem?_replicate]
  simp [d,show j-i-1<n-i from by omega]

theorem witness {j : Nat} (a : j ≤ l.length) :
    Listen.Gives (group g) (state x .late) (scan f m l)
      (state (keep x (pick g x f l)) .early) (j+1) (j == index g x l) .early := by
  refine ⟨_,ordered_macro valid,congrArg Receipt.finish (armed (g:=g) (x:=x) (f:=f) (m:=m) (l:=l)),?_⟩
  have e := congrArg Receipt.bits (armed (g:=g) (x:=x) (f:=f) (m:=m) (l:=l))
  change ((run _ _ _).words.map Pair.left) = _ at e
  have t := congrArg (fun u : List Bool => u[j+1]?) e
  simp only [List.getElem?_map, position (show index g x l ≤ l.length from List.findIdx_le_length) a] at t
  exact Option.map_eq_some_iff.mp t

def feasible (g : List ι) (x : Mask ι) (l : List (Date ι)) := l.any (accepts g x)

theorem sentinel : (l.length == index g x l) = !feasible g x l := by
  apply Bool.eq_iff_iff.mpr
  simp [index,feasible,eq_comm (a:=l.length),List.findIdx_eq_length]

theorem fallback :
    Listen.Gives (group g) (state x .late) (scan f m l)
      (state (keep x (pick g x f l)) .early) (l.length+1) (!feasible g x l) .early := by
  rw [←sentinel]
  exact witness (Nat.le_refl _)

end Pinwheel.Collective.Flow.Silence
