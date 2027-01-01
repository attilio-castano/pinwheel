import Pinwheel.Collective.StandingsWeave

/-! One run gives a public prefix, a policy sample and one pair of dates per member. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}
variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}
variable {us vs : List (Field ι)}
variable {β : Type} {emit : β → List (Column ι)} {price : β → Nat → Nat} {ls : List β}
variable {allLive : Bool} {bs cs : List Bool} {v1 : Nat → Nat}

open Program.StreamingReady Pipeline
open Duplex (stop stamp observed)
open Inhibit (Board fetched endTX)

variable {depth height : Nat} {b0 : Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
  {claim : ι → Nat → Nat → Nat → Prop}
  {rows : List (Row ι)}

structure Connected (b : Board depth ι) (g : Group ι) (meter : Execution depth prog)
    (rx : Execution height readout) (policy : Skew.Line) (t d k : Nat) (w : List (Action ι))
    : Prop where
  ready : Duplex.Given b g t w
  clear : Duplex.Clear b g (stop t w.length) w.length
  still : Duplex.Still b g (stop t w.length) w.length
  measure : Duplex.CounterAt b g meter (schedule t d k) t w
  query : Duplex.Policy meter rx t w.length policy

def slots (d k : Nat) := k*(d+1)+1

structure Delivers (b : Board depth ι) (g : Group ι) (c : Field ι)
    (rx : Execution height readout) (policy : Skew.Line) (t d k : Nat) (zs : List Nat)
    (claim : ι → Nat → Nat → Nat → Prop) : Prop where
  list : decode d k ((observed b g t (slots d k+1)).take (slots d k)) = zs.take k
  bit : Cadence.Sample rx (t+1) (stamp t (slots d k) (address d k zs)) (policy (address d k zs))
  dates : ∀ i, Member g c i → ∃ r u,
    fetched (b.r i) (stop t (slots d k) + r*4+4) ∧
    fetched (b.d i) (endTX (stop t (slots d k)) (slots d k) + u*12+4) ∧
    claim i (slots d k) r u

def Valid (g : Group ι) (c : Field ι) (w : List (Action ι))
    (claim : ι → Nat → Nat → Nat → Prop) : Prop :=
  ∀ i, Member g c i → claim i w.length (rLeft g w i) (dLeft g w i)

theorem physical (fit : ∀ i, f i < 2^d) (e : Aligned d f rs)
    (proof : Valid g c (tape c a rs) claim)
    (z : Connected b0 g meter rx policy t d rs.length (tape c a rs)) :
    Delivers b0 g c rx policy t d rs.length (roster g c a d f) claim := by
  have n : (tape c a rs).length = slots d rs.length := by simp [slots,tape,lengths e]
  obtain ⟨obs,dates,sample⟩ := Duplex.physical z.ready z.clear z.still z.measure z.query
  rw [selected fit e,n] at sample
  refine ⟨?_,sample,?_⟩
  · rw [←n,obs,←Duplex.size g initial (tape c a rs),List.take_left]
    exact sorted fit e
  · intro i hi
    rw [←n]
    exact ⟨_,_,dates.relays i hi.1,dates.detectors i hi.1,proof i hi⟩

theorem combine
    (requests : ∀ i, Member g c i → Aligned us.length (label us) (alone rows i))
    (proof : ∀ i, Member g c i → let v := tape c a (alone rows i)
      claim i v.length (rLeft g v i) (dLeft g v i))
    (z : Connected b0 g meter rx policy t us.length rows.length (tape c a (overlay us rows))) :
    Delivers b0 g c rx policy t us.length rows.length (listOf g c a us) claim := by
  have len : (overlay us rows).length = rows.length := by simp [overlay]
  rw [←len] at z ⊢
  apply physical (label_fit us) legal _ z
  intro i hi
  obtain ⟨n,e⟩ := independent (a:=a) hi (requests i hi)
  simp only [record,Prod.mk.injEq] at e
  rw [n,e.1,e.2]
  exact proof i hi

theorem standing (z : Connected b0 g meter rx policy t us.length k (tape c a (dense us k))) :
    Delivers b0 g c rx policy t us.length k (listOf g c a us)
      (fun i n r d => localRank n r d = if a i then min (place g c a us i) (k+1) else 0) := by
  have e : Aligned us.length (label us) (dense us k) := by
    intro xs h
    simp [dense,ask] at h
    rw [h.2]
    exact valid
  have y := physical (t:=t) (meter:=meter) (rx:=rx) (policy:=policy) (b0:=b0)
    (a:=a) (g:=g) (c:=c) (label_fit us) e
    (claim:=fun i n r d => localRank n r d = if a i then min (place g c a us i) (k+1) else 0)
    (fun _ hi => privateRank hi)
  have len : (dense us k).length = k := by simp [dense,ask]
  rw [len] at y
  exact y z

end Pinwheel.Collective.Standings
