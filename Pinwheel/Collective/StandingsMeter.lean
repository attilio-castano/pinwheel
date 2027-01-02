import Pinwheel.Collective.StandingsRead

/-! Place one policy address after the sort. It counts nonempty rounds, up to a known offset. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}
variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}

open Duplex (total meets)

variable {mask : Nat → Pair} {ms ns ws : List Pair}

def timed (mask : Nat → Pair) (t : Nat) : List Pair → Prop
  | [] => True
  | m::ms => mask t = m ∧ timed mask (t+12) ms

def controls (d : Nat) : Nat → List Pair
  | 0 => []
  | k+1 => List.replicate d empty ++ ⟨true,false⟩ :: controls d k

def selectAt (t : Nat) (ms : List Pair) (j : Nat) : Pair := ms[(j-t)/12]?.getD empty

def schedule (t d k : Nat) := selectAt t (full :: controls d k)

def address (d k : Nat) (zs : List Nat) := k*d + min k zs.length

theorem clocked (h : ∀ j, mask (t+12*j) = ms[j]?.getD empty) : timed mask t ms := by
  induction ms generalizing t
  · trivial
  rename_i m ms ih
  refine ⟨by simpa using h 0,ih ?_⟩
  intro j
  simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 12] using h (j+1)

theorem wired : timed (schedule t d k) t (full :: controls d k) := by
  apply clocked
  intro j
  simp [schedule,selectAt]

theorem pad (h : timed mask t (List.replicate ws.length empty ++ ms)) :
    timed mask (t+12*ws.length) ms ∧
    total mask t (ws++ns) = ws.length + total mask (t+12*ws.length) ns := by
  induction ws generalizing t
  · simpa [total] using h
  rename_i m ws ih
  rw [List.length_cons,List.replicate_succ,List.cons_append,timed] at h
  obtain ⟨a,b⟩ := ih h.2
  rw [List.length_cons,List.cons_append,total,h.1,b]
  rw [show t+12*(ws.length+1) = t+12+12*ws.length by omega]
  exact ⟨a,by simp [meets,empty]; omega⟩

theorem Table.tally (r : Table g c s f zs) (e : Aligned d f rs)
    (h : timed mask t (controls d rs.length)) :
    total mask t (future g c s rs).words = address d rs.length zs := by
  induction rs generalizing s t zs
  · simp [future,body,play,total,address]
  rename_i xs rs ih
  obtain ⟨a,u⟩ := e.cons
  rw [List.length_cons,controls] at h
  have len : (result g c s xs).words.length = d := by
    simpa [answers,a.1] using size (xs:=xs) (g:=g) (c:=c) (s:=s)
  conv at h => arg 3; lhs; arg 1; rw [←len]
  obtain ⟨clock,step⟩ := pad (ns:=closing g c s xs :: (future g c (out g c s xs) rs).words) h
  rw [len,timed] at clock
  rw [len] at step
  rw [words,chunk,List.append_assoc,List.singleton_append,List.length_cons,step,total,clock.1,
    ih (r.shift a) u clock.2]
  cases zs
  · have p : (closing g c s xs).left = false := Bool.eq_false_iff.mpr (mt report.mp r.absent)
    simp [meets,p,address,Nat.succ_mul] <;> omega
  · simp [meets,report.mpr r.on,address,Nat.succ_mul] <;> omega

theorem selected (fit : ∀ i, f i < 2^d) (e : Aligned d f rs) :
    total (schedule t d rs.length) t (play g initial (tape c a rs)).words =
      address d rs.length (roster g c a d f) := by
  obtain ⟨startMask,h⟩ := wired (d:=d) (t:=t) (k:=rs.length)
  have b : (vote g (load c a) initial).right = false := by
    simp [vote,offers,Duplex.state,initial,load,off]
  rw [tape,play,total,startMask]
  change _ + total _ _ (future g c (enter g c a) rs).words = _
  rw [(loaded fit).tally e h]
  simp [meets,full,b]

end Pinwheel.Collective.Standings
