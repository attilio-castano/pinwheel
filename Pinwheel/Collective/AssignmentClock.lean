import Pinwheel.Collective.AssignmentSolve

/-! Lift ranking and any number of private listener readings together. Keep the same pulse meter and policy. -/
namespace Pinwheel.Collective.Assignment

open Standings (Field Member Column Live digit retire load enter)
open Duplex (Action Pair States Phase Offer vote next offers off play initial full)
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {c o a h : Field ι} {i j : ι} {s t : States ι}
  {p : Column ι} {d k n m x y : Nat}
variable {q : Pulse ι} {e : Event ι} {es fs : List (Event ι)}
variable {ps : List (Pulse ι)} {rs : List (List (Pulse ι))}
variable {f : ι → Nat} {zs ys xs : List Nat}
variable {b : ι → Nat} {plans : List (ι → Nat)} {us : List (Field ι)}
  {cs : List (Column ι)}

open Standings (dLeft rLeft record)
open Program.StreamingReady Pipeline

variable {depth height : Nat} {b0 : Inhibit.Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
  {start : Nat} {claim : ι → Nat → Nat → Nat → Prop}

def everyone (c o : Field ι) : Field ι := fun i => c i || o i

def main (c a : Field ι) (rs : List (List (Pulse ι))) :=
  Standings.tape c a (slots rs)

def priceAt (g : Group ι) (w : List (Action ι)) (i : ι) := (w.length,record g w i)

theorem dateLength : (tape c o a rs).length = (main c a rs).length := by
  simp [tape,main,Standings.tape,←clean]

theorem unchanged (z : Roles g c o) :
    (play g initial (tape c o a rs)).words = (play g initial (main c a rs)).words := by
  have e := (mirror (es:=rows rs) z (linked (a:=a))).words
  unfold run base enter at e
  rw [clean] at e
  simp [tape,main,Standings.tape,play,e]

theorem preserved (z : Roles g c o) (hi : Member g c i) :
    priceAt g (tape c o a rs) i = priceAt g (main c a rs) i := by
  have e := mirror (es:=rows rs) z (linked (a:=a))
  have r := e.r i hi.1 (z.native hi)
  have d := e.d i hi.1 (z.native hi)
  unfold run base enter at r d
  rw [clean] at r d
  simp only [priceAt,record,rLeft,dLeft,dateLength]
  simp only [tape,main,Standings.tape,play,Duplex.payR,Duplex.payD,r,d]

theorem publicList (z : Roles g c o) (fit : ∀ i, f i < 2^d)
    (e : Standings.Aligned d f (slots rs)) :
    Standings.decode d rs.length (play g initial (tape c o a rs)).words =
    (Standings.roster g c a d f).take rs.length := by
  rw [unchanged z]
  have y := Standings.sorted (g:=g) (c:=c) (a:=a) fit e
  simpa [slots,main] using y

theorem address (z : Roles g c o) (fit : ∀ i, f i < 2^d)
    (e : Standings.Aligned d f (slots rs)) :
    Duplex.total (Standings.schedule start d rs.length) start
      (play g initial (tape c o a rs)).words =
    Standings.address d rs.length (Standings.roster g c a d f) := by
  rw [unchanged z]
  have y := Standings.selected (g:=g) (c:=c) (a:=a) (t:=start) fit e
  simpa [slots,main] using y

theorem physical (z : Roles g c o) (fit : ∀ i, f i < 2^d)
    (e : Standings.Aligned d f (slots rs))
    (proof : Standings.Valid g (everyone c o) (tape c o a rs) claim)
    (v : Standings.Connected b0 g meter rx policy start d rs.length (tape c o a rs)) :
    Standings.Delivers b0 g (everyone c o) rx policy start d rs.length
      (Standings.roster g c a d f) claim := by
  have n : (tape c o a rs).length = Standings.slots d rs.length := width e
  obtain ⟨obs,dates,sample⟩ := Duplex.physical v.ready v.clear v.still v.measure v.query
  rw [address z fit e,n] at sample
  refine ⟨?_,sample,?_⟩
  · rw [←n,obs,←Duplex.size g initial (tape c o a rs),List.take_left]
    exact publicList z fit e
  · intro i hi
    rw [←n]
    exact ⟨_,_,dates.relays i hi.1,dates.detectors i hi.1,proof i hi⟩

theorem memberRank (z : Roles g c o) (hi : Member g c i) :
    let w := tape c o a (script us plans)
    Standings.localRank w.length (rLeft g w i) (dLeft g w i) =
      if a i then min (Standings.place g c a us i) (plans.length+1) else 0 := by
  have e := preserved (a:=a) (rs:=script us plans) z hi
  simp only [priceAt,record,Prod.mk.injEq] at e
  dsimp only
  rw [e.1,e.2.1,e.2.2,main,contest]
  exact Standings.privateRank hi

theorem assign (z : Roles g c o)
    (p : ∀ i, Member g o i → Plan us.length (demand plans i))
    (v : Standings.Connected b0 g meter rx policy start us.length plans.length
      (tape c o a (script us plans))) :
    Standings.Delivers b0 g (everyone c o) rx policy start us.length plans.length
      (Standings.listOf g c a us) (fun i n r u =>
        if o i then Solves us.length plans.length (Standings.listOf g c a us) (demand plans i) n r u
        else Standings.localRank n r u =
          if a i then min (Standings.place g c a us i) (plans.length+1) else 0) := by
  have len : (script us plans).length = plans.length := by simp [script]
  rw [←len] at v ⊢
  apply physical z (Standings.label_fit us) aligned _ v
  intro i hi
  rw [len]
  cases h : o i
  · have m : Member g c i := ⟨hi.1,by simpa [everyone,h] using hi.2⟩
    exact memberRank z m
  · have m : Member g o i := ⟨hi.1,h⟩
    exact solve z m (p i m)

end Pinwheel.Collective.Assignment
