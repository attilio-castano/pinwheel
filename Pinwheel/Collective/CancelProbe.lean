import Pinwheel.Collective.CancelPhysical

/-! Read one public witness bit without changing any previous agreement or spending a pair credit. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

def probe : Action ι := duel fun _ => .left

def query (w : List (Action ι)) := w ++ [probe]

def odd (n : Nat) : Pair := ⟨n % 2 == 1,false⟩

theorem prints (w v : List (Action ι)) (xs : List ι) :
    log (w++v) xs = log w xs ++ log v (run w xs) := by
  induction w generalizing xs
  · rfl
  rename_i u w ih
  simp only [List.cons_append,run,log,ih]

theorem probeQuiet (xs : List ι) : quiet probe xs := by
  exact fun _ _ _ _ => rfl

theorem retained (w : List (Action ι)) (xs : List ι) :
    run (query w) xs = run w xs := by
  rw [query,concat,run,fixed (probeQuiet _),run]

theorem duels.query (d : duels w) : duels (Cancel.query w) := by
  intro u m
  rcases List.mem_append.mp m with a|a
  · exact d u a
  obtain rfl := List.mem_singleton.mp a
  exact ⟨_,rfl⟩

theorem probeValue (h : Small w xs) (nod : xs.Nodup) :
    send (probe (ι:=ι)) (run w xs) = odd xs.length := by
  have c := h.count nod
  cases e : run w xs
  · simp [e] at c
    simp [send,odd,←c]
  rename_i a tail
  simp [e] at c
  have z : xs.length % 2 = 1 := by omega
  simp [send,probe,duel,odd,z]

theorem Small.readout (h : Small w xs) (nod : xs.Nodup) :
    log (query w) xs = log w xs ++ [odd xs.length] := by
  rw [query,prints,log,probeValue h nod,log]

theorem Small.address (h : Small w xs) (nod : xs.Nodup) (d : duels w) :
    pairs (query w) xs = xs.length / 2 := by
  have c := conservation d h.narrow nod
  rw [h.count nod] at c
  unfold pairs at *
  rw [h.readout nod,List.countP_append]
  simp [accept,odd]
  omega

end Pinwheel.Collective.Cancel
