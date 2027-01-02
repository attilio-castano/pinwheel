import Pinwheel.Collective.FlowLayout
import Pinwheel.Collective.FlowProbe

/-! A complete register program with one simultaneous setup step, a
sequence of private tables and one non-destructive probe. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {I J : Type} [DecidableEq I] [DecidableEq J] {is : List I} {js : List J}
  {fs : List (Bits I J → Bits I J)} {x : Bits I J} {g : List (Site I J)}
  {i : I ⊕ J}

def loadBits (x : Bits I J) : Action (Site I J) :=
  issue false false ⟨fun _ => true,fun j => match j with
    | .bit i => !x i
    | _ => false⟩

def chooseBit (i : I ⊕ J) : Site I J → Bool
  | .bit j => decide (i = j)
  | _ => false

def schedule (is : List I) (js : List J) (x : Bits I J) (fs : List (Bits I J → Bits I J)) :=
  loadBits x :: pipeline is (indices is js) (labels is) fs

omit [DecidableEq I] [DecidableEq J] in
theorem loaded (h : Covers g) : step g (loadBits x) (forget initial) = stored x := by
  have a : any g (forget initial) (fun _ => true) = true :=
    any_iff.mpr ⟨.row (fun _ => false),h _,rfl,rfl⟩
  funext j
  rw [loadBits,change,a]
  cases j
  · rename_i k
    cases e : x k <;> simp [effect,free,mark,stored,forget,initial,hold,e]
  all_goals rfl

theorem chosen (h : Covers g) : any g (stored x) (chooseBit i) = x i := by
  rw [Bool.eq_iff_iff,any_iff]
  constructor
  · rintro ⟨j,_,e,w⟩
    cases j <;> simp [chooseBit,stored] at e w <;> grind
  intro e
  exact ⟨.bit i,h _,by simp [stored,e],by simp [chooseBit]⟩

theorem sample_bit (a : Covers is) (b : Covers js) :
    residual (layout is js) (schedule is js x fs) (chooseBit i) = compute x fs i := by
  have h := layout_cover a b
  rw [residual,schedule,finish_cons,loaded h,execute h (indices_cover a b) a (label_cover a),chosen h]

theorem ready_schedule : Valid (schedule is js x fs) := by
  rw [schedule,valid_cons]
  exact ⟨.inl rfl,pipeline_valid⟩

theorem latency (m : 0 < is.length + js.length) :
    (ask (schedule is js x fs) (chooseBit i)).length =
      fs.length * (3*(is.length + js.length) + 2^is.length + 1) + 2 := by
  have h : 0 < (indices is js).length := by simpa [indices]
  rw [ask,List.length_append,schedule,List.length_cons,cost h,label_count]
  simp [indices]

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (Board)
open Cadence (Sample)

variable {k l a c t : Nat} {b : Board a (Site (Fin k) (Fin l))}
  {p : Program} {h : Execution a p} {p' : Program} {rx : Execution c p'}
  {z : Bits (Fin k) (Fin l)} {j : Fin k ⊕ Fin l}
  {ws : List (Bits (Fin k) (Fin l) → Bits (Fin k) (Fin l))}

def compiled (k l : Nat) (z : Bits (Fin k) (Fin l))
    (ws : List (Bits (Fin k) (Fin l) → Bits (Fin k) (Fin l))) :=
  schedule (List.finRange k) (List.finRange l) z ws

def sites (k l : Nat) := layout (List.finRange k) (List.finRange l)

theorem device (r : Readout b h rx (sites k l) t (compiled k l z ws) (chooseBit j)) :
    let n := (compiled k l z ws).length
    Sample rx (t+1) (stamp t (n+1) (n+(compute z ws j).toNat)) (compute z ws j = true) := by
  exact readout ready_schedule (sample_bit List.mem_finRange List.mem_finRange) r

theorem resources (m : 0 < k + l) :
    (sites k l).length = 2*(k+l)+2^k+(k+l)*2^l ∧
    (ask (compiled k l z ws) (chooseBit j)).length = ws.length*(3*(k+l)+2^k+1)+2 := by
  unfold sites compiled
  rw [layout_count,latency (by simpa)]
  simp

end Pinwheel.Collective.Flow
