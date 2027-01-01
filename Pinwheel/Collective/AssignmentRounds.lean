import Pinwheel.Collective.AssignmentScan

/-! One placement per distinct key. Pad the absent part of a short roster with level d+1. -/
namespace Pinwheel.Collective.Assignment

open Standings (Field Member Column Live digit retire load enter)
open Duplex (Action Pair States Phase Offer vote next offers off play initial full)
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {c o a h : Field ι} {i j : ι} {s t : States ι}
  {p : Column ι} {d k n m x y : Nat}
variable {q : Pulse ι} {e : Event ι} {es fs : List (Event ι)}
variable {ps : List (Pulse ι)} {rs : List (List (Pulse ι))}

def rows (rs : List (List (Pulse ι))) := rs.flatMap round

def slots (rs : List (List (Pulse ι))) := rs.map asks

def choices (rs : List (List (Pulse ι))) (i : ι) := rs.map fun ps => marks ps i

def tape (c o a : Field ι) (rs : List (List (Pulse ι))) :=
  load c a :: (rows rs).map (listen c o)

def score (bs : List Bool) (y : Nat) := (bs.take y).countP id

def evaluate (ms : List (List Bool)) (xs : List Nat) := (ms.zipWith score xs).sum

def replay (g : Group ι) (c o : Field ι) (t : States ι) (rs : List (List (Pulse ι))) :=
  run g c o t (rows rs)

variable {f : ι → Nat} {zs ys xs : List Nat}

theorem clean : (rows rs).map (plain c) = Standings.body c (slots rs) := by
  induction rs
  · rfl
  rename_i ps rs ih
  unfold rows at ih ⊢
  rw [List.flatMap_cons,List.map_append,ih,round,List.map_append,project]
  rfl

theorem width (e : Standings.Aligned d f (slots rs)) :
    (tape c o a rs).length = rs.length*(d+1)+1 := by
  have h := Standings.lengths (c:=c) e
  rw [←clean,List.length_map,slots,List.length_map] at h
  simp [tape,h]

theorem combine :
    replay g c o t (ps::rs) = Duplex.chain (run g c o t (round ps))
      (replay g c o (run g c o t (round ps)).finish rs) := by
  unfold replay rows run
  rw [List.flatMap_cons,List.map_append,Duplex.concat]

theorem firstLevel (r : Standings.Table g c s f zs) (e : Standings.Same d f (asks ps)) :
    Standings.best g c s (asks ps) = zs.headD 0 := by
  cases zs
  · exact Standings.emptyWin r.absent
  · exact r.max e

theorem allocate : supplyList d (k+1) zs =
    tier d (zs.headD 0) :: supplyList d k zs.tail := by
  cases zs
  · rw [supplyEmpty,List.replicate_succ,List.tail_nil,supplyEmpty]
    simp [zero]
  · exact supplyStep

theorem beginWith (e : Standings.Same d f (asks ps)) : ps.length = d := by
  simpa [asks] using e.1

def allOn (rs : List (List (Pulse ι))) (i : ι) := ∀ ps ∈ rs, direct ps i

theorem packet (z : Roles g c o) (hi : Member g o i) (l : Live t i)
    (v : Linked g c o s t) (r : Standings.Table g c s f zs)
    (e : Standings.Aligned d f (slots rs)) (h : allOn rs i) :
    let x := replay g c o t rs
    let levels := supplyList d rs.length zs
    Live x.finish i ∧ x.relayHits i = evaluate (choices rs i) levels ∧
      x.detectorHits i + levels.sum = rs.length*(d+1) := by
  induction rs generalizing s t zs
  · exact ⟨l,rfl,by simp [replay,run,rows,play,supplyList]⟩
  rename_i ps rs ih
  have a : Standings.Aligned d f (asks ps :: slots rs) := e
  obtain ⟨b,w⟩ := a.cons
  obtain ⟨live,x,y⟩ := roundPay (ps:=ps) z hi l
  rw [scale z v (h _ List.mem_cons_self),firstLevel r b,beginWith b] at x y
  obtain ⟨finish,u,h⟩ := ih live (returnTo z v) (r.shift b) w
    (fun _ a => h _ (List.mem_cons_of_mem _ a))
  dsimp only
  rw [combine,List.length_cons,allocate]
  refine ⟨finish,?_,?_⟩
  · simp only [Duplex.chain,Inhibit.plus]
    simp only [x,u,choices,List.map_cons,evaluate,List.zipWith_cons_cons,List.sum_cons,score]
  · simp only [Duplex.chain,Inhibit.plus,List.sum_cons,Nat.succ_mul]
    omega

theorem reader (z : Roles g c o) (hi : Member g o i)
    (fit : ∀ i, f i < 2^d) (e : Standings.Aligned d f (slots rs)) (h : allOn rs i) :
    let w := tape c o a rs
    let levels := supplyList d rs.length (Standings.roster g c a d f)
    w.length - Standings.rLeft g w i = 1 + evaluate (choices rs i) levels ∧
    Standings.dLeft g w i = 1 + levels.sum := by
  have l := availableCover (g:=g) (a:=a) (z.apart i hi.1 hi.2)
  obtain ⟨_,r,b⟩ := packet z hi l linked (Standings.loaded fit) e h
  dsimp only
  have h := (Duplex.price g initial (tape c o a rs) i).1
  rw [Standings.rLeft,Nat.sub_sub_self h,Standings.dLeft,width e]
  have hit : (offers (load c a) initial i != .silent).toNat = 1 := rfl
  have fee : (off (next g (load c a) initial i)).toNat = 0 := by
    rw [show next g (load c a) initial i = .live from l]
    rfl
  simp only [tape,play,Duplex.payR,Duplex.payD,hit,fee]
  unfold replay run enter at r b
  omega

end Pinwheel.Collective.Assignment
