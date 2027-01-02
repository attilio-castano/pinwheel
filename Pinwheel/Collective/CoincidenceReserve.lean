import Pinwheel.Collective.CoincidenceOverflow

/-! Use the reserve bit for free or require it for each counted approval. -/
namespace Pinwheel.Collective.Coincidence

open Standings (Field Member)
open Duplex (Pair Offer Action play initial full empty next vote off offers States)
open Checkpoint (awake)
variable {ι : Type} {g : List ι} {s : States ι} {i : ι} {a p c o : Field ι} {w : List (Action ι)}
variable {q : Poll ι} {qs : List (Poll ι)}
open Checkpoint (Dedicated speak yeses count)
variable {ps : List (Field ι)}
open Standings (Live Table Active Aligned roster)
open Assignment (Roles)
open Checkpoint (assembled tape standard slots Entry)
variable {f : ι → Nat} {d : Nat} {rs : List (List (Entry ι))} {zs : List Nat}
variable {b : Bool}
open Program.StreamingReady Pipeline
open Duplex (stop stamp observed)
open Inhibit (Board)
variable {depth height : Nat} {b0 : Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
variable {t : Nat}

def guarded (c : Field ι) (b : Bool) (p : Field ι) :=
  {borrow c p with select := ⟨true,b⟩}

def eligibleCount (g : List ι) (c a : Field ι) (d : Nat) (f : ι → Nat)
    (rs : List (List (Entry ι))) (ps : List (Field ι)) (b : Bool) :=
  if b && decide ((roster g c a d f).length ≤ rs.length) then 0
  else count (yeses g (Checkpoint.passes g c a d f rs) ps)

theorem firstVote :
    pass g a (guarded c b p) = (speak g a p && (!b || (both g a (borrow c p)).right)) := by
  have h : (both g a (borrow c p)).left = speak g a p := by
    simpa [pass,Duplex.meets,show (borrow c p).select = ⟨true,false⟩ from rfl] using
      (onA (g:=g) (c:=c) (a:=a) (p:=p))
  change ((both g a (borrow c p)).left && (!b || (both g a (borrow c p)).right)) = _
  rw [h]

theorem rankSafe (e : w ≠ []) (h : c i = true) :
    rank g (extend w (ps.map (guarded c b))) i = rank g w i := by
  apply preserved e
  rw [List.length_map]
  induction ps
  · rfl
  rename_i p ps ih
  simp only [uses,List.map_cons,List.countP_cons,List.length_cons] at ih ⊢
  rw [ih]
  by_cases u : p i = true <;> simp [guarded,borrow,h,u]

theorem reserveCount (z : Roles g c o) (h : Dedicated g o ps) (fit : ∀ i, f i < 2^d)
    (e : Aligned d f (slots rs)) :
    active g (awake (assembled g c o a rs).finish) (ps.map (guarded c b)) =
      eligibleCount g c a d f rs ps b := by
  unfold eligibleCount
  rw [←Checkpoint.gate z fit e h]
  induction ps
  · simp [yeses,count,active]
  rename_i p ps ih
  have u := ih fun q v => h q (List.mem_cons_of_mem _ v)
  have y := surplus (a:=a) z (h p List.mem_cons_self) fit e
  simp only [List.map_cons,active,yeses,count,List.countP_cons,firstVote,id_eq] at u ⊢
  rw [u]
  cases b <;> simp [y] <;> split <;> simp_all <;> omega

theorem reserve (z : Roles g c o) (h : Dedicated g o ps) (fit : ∀ i, f i < 2^d)
    (e : Aligned d f (slots rs))
    (v : Joined b0 g meter rx policy t (tape c o a rs) (ps.map (guarded c b))) :
    Output b0 g rx policy t (tape c o a rs) (ps.map (guarded c b))
      (eligibleCount g c a d f rs ps b) ∧
    ∀ i, Member g c i → rank g (extend (tape c o a rs) (ps.map (guarded c b))) i =
      rank g (tape c o a rs) i := by
  rw [←reserveCount z h fit e]
  exact ⟨physical v,fun i m => rankSafe (by simp [tape]) m.2⟩

end Pinwheel.Collective.Coincidence
