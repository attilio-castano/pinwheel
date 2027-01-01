import Pinwheel.Collective.DispatchReceipts

/-! The selected contact is one before retirement. Charge every mask and every
other slot even when a bit is ignored. -/
namespace Pinwheel.Collective.Dispatch

open Standings (Field label hasZero)
open Opportunity (Role Round after remains Legal bids winner observed message)
open Port (cover desk car)

variable {n s a j m k t u : Nat} {g : List (Port n)} {l : Field (Port n)}
  {x : Matrix n s} {b : Pool n} {F : Format n s} {v : Fin n}
  {p : Offer s} {d : Plan s} {r : Price s} {z : Port n}

open Opportunity (pool receipt Valid at_exit complete)

variable {f : Nat → Format n s} {xs : List (Round (Port n))}

open Duplex (Pair total meets empty)
open Standings (timed selectAt)

variable {mask : Nat → Pair} {clock : Nat} {ms ns : List Pair} {pick : Word}

def control (w : Nat) (sel : Bool) (ms : List Pair) :=
  List.replicate (w-1) empty ++ Pair.mk false sel :: empty :: ms

def fee (w : Nat) (sel : Bool) := w + (!sel).toNat

theorem suffix (bs : List Bool) (p : 0 < bs.length) :
    ∃ ps, ps.length + 1 = bs.length ∧ bs = ps ++ [(Radix.value bs).testBit 0] := by
  obtain ⟨z,ws,h⟩ := List.exists_cons_of_ne_nil (l:=bs.reverse) (by
    rw [ne_eq,List.reverse_eq_nil_iff]; intro e; rw [e] at p; contradiction)
  have e : bs = ws.reverse ++ [z] := by simpa using congrArg List.reverse h
  rw [e]
  refine ⟨ws.reverse,by simp,?_⟩
  rw [Standings.combined,Nat.testBit_zero]
  cases z <;> simp [Radix.value]

theorem Good.pos (h : Good F) : 0 < F.width := by
  have m := h.fallback_fit none
  by_cases y : F.width = 0
  · rw [y,Nat.pow_zero] at m
    omega
  omega

theorem bit_split (m : Ready g l t (k+1)) (h : Good F) :
    let row := contest t F x p j
    ∃ ps : List Pair, ps.length+1 = F.width ∧ message g l row =
      ps ++ [Pair.mk true ((winner g l row).testBit 0),⟨true,false⟩] := by
  let row := contest t F x p j
  have c : candidate g l row (desk t) := m.reserve
  obtain ⟨_,i,_,e⟩ := best_of c
  let bs := row.bits.map (fun f => f i)
  have a : bs.length = F.width := by rw [List.length_map,contest_size]
  obtain ⟨ws,s,y⟩ := suffix bs (by rw [a]; exact h.pos)
  rw [show Radix.value bs = winner g l row from e] at y
  refine ⟨ws.map (fun b => ⟨true,b⟩),by rw [List.length_map,s,a],?_⟩
  rw [active_message c,actual_bits e,←show bs = row.bits.map (fun f => f i) from rfl,y]
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  rfl

theorem metered {sel u b : Bool} (e : sel = true → u = b) :
    (meets ⟨false,sel⟩ ⟨true,u⟩).toNat = (!sel).toNat + (sel && b).toNat := by
  cases sel
  · rfl
  simp [meets,e rfl]

theorem count_at {ps : List Pair} {sel u b : Bool}
    (e : sel = true → u = b)
    (p : timed mask clock (control (ps.length+1) sel ms)) :
    let tick := clock + 12*((ps.length+1)+1)
    timed mask tick ms ∧
    total mask clock (ps ++ ⟨true,u⟩ :: ⟨true,false⟩ :: ns) =
      fee (ps.length+1) sel + (sel && b).toNat + total mask tick ns := by
  rw [control,Nat.add_sub_cancel] at p
  obtain ⟨q,w⟩ := Standings.pad (ns:=⟨true,u⟩ :: ⟨true,false⟩ :: ns) p
  rw [timed,timed] at q
  have e' : clock + 12*((ps.length+1)+1) = clock+12*ps.length+12+12 := by omega
  dsimp only
  rw [e',w,total,total,q.1,q.2.1,metered e]
  exact ⟨q.2.2,by simp only [fee,show (meets empty ⟨true,false⟩).toNat = 1 from rfl]; omega⟩

theorem contest_meter {sel : Bool} (m : Ready g l t (k+1)) (h : Good F)
    (b : sel = true → Tagged F) (p' : timed mask clock (control F.width sel ms)) :
    let tick := clock+12*(F.width+1)
    timed mask tick ms ∧
    total mask clock (message g l (contest t F x p j) ++ ns) =
      fee F.width sel + (sel && filled x j (free l) p).toNat + total mask tick ns := by
  obtain ⟨ps,a,y⟩ := bit_split (x:=x) (p:=p) (j:=j) m h
  dsimp only
  rw [y,List.append_assoc,←a]
  rw [←a] at p'
  exact count_at (fun z => occupied m (b z)) p'

end Pinwheel.Collective.Dispatch
