import Pinwheel.Collective.CoincidenceFees

/-! Count any combination of empty, single-sided and simultaneous votes. -/
namespace Pinwheel.Collective.Coincidence

open Standings (Field Member)
open Duplex (Pair Offer Action play initial full empty next vote off offers States)
open Checkpoint (awake)
variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {a p c o : Field ι} {w : List (Action ι)}
variable {q : Poll ι} {qs : List (Poll ι)}
open Duplex (total meets)
open Standings (timed selectAt)
variable {t : Nat} {mask : Nat → Pair} {ws : List Pair}

def readMask (t n : Nat) (qs : List (Poll ι)) :=
  selectAt t (List.replicate n empty ++ qs.map Poll.select)

theorem charge (h : timed mask t (qs.map Poll.select)) :
    total mask t (qs.map (both g a)) = active g a qs := by
  induction qs generalizing t
  · rfl
  rename_i b bs ih
  rw [List.map_cons,timed] at h
  rw [List.map_cons,total,h.1,ih h.2]
  simp only [active,List.countP_cons,pass]
  by_cases v : meets b.select (both g a b) = true <;> simp [v,Nat.add_comm]

theorem index :
    total (readMask t ws.length qs) t (ws ++ qs.map (both g a)) = ws.length + active g a qs := by
  have e : timed (readMask t ws.length qs) t
      (List.replicate ws.length empty ++ qs.map Poll.select) := by
    apply Standings.clocked
    intro j
    simp [readMask,selectAt]
  obtain ⟨b,h⟩ := Standings.pad (ns:=qs.map (both g a)) e
  rw [h,charge b]

theorem address :
    total (readMask t w.length qs) t (play g initial (extend w qs)).words =
      w.length + active g (awake (play g initial w).finish) qs := by
  have h := index (t:=t) (ws:=(play g initial w).words) (qs:=qs) (g:=g)
    (a:=awake (play g initial w).finish)
  rw [Duplex.size] at h
  rw [result.2.1,h]

end Pinwheel.Collective.Coincidence
