import Pinwheel.Collective.CheckpointRow

/-! A series of rows earns fees exactly through the first failure. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}

def book (i : ι) : List (List (Entry ι)) → List Nat → Result
  | [],_ => unit
  | ps::rs,zs => link (receipt i ps (zs.headD 0)) (book i rs zs.tail)

def series (g : List ι) (c o : Field ι) (t : States ι) (rs : List (List (Entry ι))) :=
  run g c o t (circuit rs)

def slots (rs : List (List (Entry ι))) := rs.map keys

def tape (c o a : Field ι) (rs : List (List (Entry ι))) :=
  load c a :: (circuit rs).map (action c o)

def standard (c a : Field ι) (rs : List (List (Entry ι))) :=
  Standings.tape c a (slots rs)

theorem plain : (circuit rs).map (source c) = Standings.body c (slots rs) := by
  induction rs
  · rfl
  rename_i ps rs ih
  unfold circuit slots Standings.body at ih ⊢
  rw [List.flatMap_cons,List.map_append,unroll,ih,List.map_cons,List.flatMap_cons]

theorem len (c : Field ι) (e : Standings.Aligned d f (slots rs)) :
    (circuit rs).length = rs.length*(d+1) := by
  have h := Standings.lengths (c:=c) e
  rw [←plain,List.length_map,slots,List.length_map] at h
  exact h

theorem together : series g c o t (ps::rs) = Duplex.chain (first g c o t ps)
    (series g c o (first g c o t ps).finish rs) := by
  unfold series run circuit
  rw [List.flatMap_cons,List.map_append,Duplex.concat]
  rfl

theorem thenRead {v w : Duplex.Summary ι} {x y : Result}
    (a : Outcome v i n x) (h : Live v.finish i → Outcome w i m y)
    (b : Early v.finish i → Outcome w i m ⟨false,0,0⟩) :
    Outcome (Duplex.chain v w) i (n+m) (link x y) := by
  obtain ⟨q,r,d⟩ := a
  cases e : x.pass
  · simp only [phase,e,Bool.false_eq_true,if_false] at q
    obtain ⟨s,u,t⟩ := b q
    simp only [Outcome,Duplex.chain,Inhibit.plus,link,e,Bool.false_eq_true,if_false,r,u,
    Nat.add_zero]
    exact ⟨s,trivial,by simp only [Nat.add_zero] at t; omega⟩
  · simp only [phase,e,if_true] at q
    obtain ⟨s,u,t⟩ := h q
    simp only [Outcome,Duplex.chain,Inhibit.plus,link,e,if_true,r,u]
    exact ⟨s,trivial,by omega⟩

theorem account (z : Roles g c o) (hi : Member g o i) (l : Linked g c o s t)
    (h : Live t i) (r : Standings.Table g c s f zs) (e : Standings.Aligned d f (slots rs)) :
    Outcome (series g c o t rs) i (rs.length*(d+1)) (book i rs zs) := by
  induction rs generalizing s t zs
  · exact ⟨h,rfl,by simp [series,run,circuit,book,unit,play]⟩
  rename_i ps rs ih
  have a : Standings.Aligned d f (keys ps::slots rs) := e
  obtain ⟨u,v⟩ := a.cons
  rw [together,book,List.length_cons,Nat.succ_mul,Nat.add_comm]
  apply thenRead (price z hi l h r u)
  · intro y
    exact ih (follow z l) y (r.shift u) v
  · intro y
    obtain ⟨b,x,w⟩ := silence (g:=g) (c:=c) (o:=o) (es:=circuit rs) y
    rw [len c v] at w
    exact ⟨b,x,w⟩

end Pinwheel.Collective.Checkpoint
