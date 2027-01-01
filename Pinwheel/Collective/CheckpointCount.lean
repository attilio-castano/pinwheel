import Pinwheel.Collective.CheckpointSurcharge

/-! One format-independent meter. Spend all prefix credits unconditionally. -/
namespace Pinwheel.Collective.Checkpoint

open Standings (Field Member)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play empty)

variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {p a : Field ι}
  {ps : List (Field ι)} {w : List (Action ι)}
open Duplex (total meets)
open Standings (timed selectAt)
variable {t : Nat} {mask : Nat → Pair} {bs : List Bool} {ws : List Pair}

def readMask (t n m : Nat) := selectAt t (List.replicate n empty ++ List.replicate m ⟨true,false⟩)

def yeses (g : List ι) (a : Field ι) (ps : List (Field ι)) := ps.map (speak g a)

def echoA (bs : List Bool) := bs.map fun b => Pair.mk b false

def count (bs : List Bool) := bs.countP id

theorem chargeA (h : timed mask t (List.replicate bs.length ⟨true,false⟩)) :
    total mask t (echoA bs) = count bs := by
  induction bs generalizing t
  · rfl
  rename_i b bs ih
  rw [List.length_cons,List.replicate_succ,timed] at h
  change total mask t (⟨b,false⟩ :: echoA bs) = _
  rw [total,h.1,ih h.2]
  cases b <;> simp [meets,count,Nat.add_comm]

theorem pricePrefix :
    total (readMask t ws.length bs.length) t (ws ++ echoA bs) = ws.length + count bs := by
  have e : timed (readMask t ws.length bs.length) t
      (List.replicate ws.length empty ++ List.replicate bs.length ⟨true,false⟩) := by
    apply Standings.clocked
    intro j
    simp [readMask,selectAt]
  obtain ⟨a,b⟩ := Standings.pad (ns:=echoA bs) e
  rw [b,chargeA a]

theorem rowsOut {x : Duplex.Summary ι} :
    suffix g x ps = echoA (yeses g (awake x.finish) ps) := by
  simp [suffix,echoA,yeses,List.map_map,Function.comp_def,sound]

end Pinwheel.Collective.Checkpoint
