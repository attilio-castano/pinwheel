import Pinwheel.Collective.ListenWord

/-! One ledger per port, driven solely by the sequence of winners, including blank rounds. -/
namespace Pinwheel.Collective.Listen

open Assignment (level score Pulse filtered Roles Linked run replay round marks)
open Standings (Field Member Live Column enter)
open Duplex (States play initial off offers)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i : ι} {f : ι → Nat}
  {ps : List (Pulse ι)} {rs : List (List (Pulse ι))} {bs ms cs : List Bool} {d k n m : Nat}
  {xs : List (Field ι)} {zs : List Nat}

open Assignment (tape width linked availableCover)
open Duplex (next)
open Standings (load)

def Bill.add (x y : Bill) := Bill.mk (x.relay+y.relay) (x.live+y.live)

def invoice : List (List (Pulse ι)) → ι → List Nat → Bill
  | [],_,_ => ⟨0,0⟩
  | ps::rs,i,zs => (bill ps i (zs.headD 0)).add (invoice rs i zs.tail)

theorem repeated (z : Roles g c o) (hi : Member g o i) (l : Live t i)
    (a : Linked g c o s t) (r : Standings.Table g c s f zs)
    (e : Standings.Aligned d f (Assignment.slots rs)) :
    let x := replay g c o t rs
    let y := invoice rs i zs
    x.relayHits i = y.relay ∧ x.detectorHits i + y.live = rs.length*(d+1) := by
  induction rs generalizing s t zs
  · exact ⟨rfl,by simp [replay,run,Assignment.rows,play,invoice]⟩
  rename_i ps rs ih
  have ae : Standings.Aligned d f (Assignment.asks ps :: Assignment.slots rs) := e
  obtain ⟨b,w⟩ := ae.cons
  obtain ⟨live,x,y⟩ := measured z hi l a r b
  obtain ⟨u,h⟩ := ih live (Assignment.returnTo z a) (r.shift b) w
  simp only [Assignment.combine,Duplex.chain,Inhibit.plus,invoice,Bill.add,List.length_cons,
    Nat.succ_mul,x,u]
  exact ⟨trivial,by omega⟩

theorem cost (z : Roles g c o) (hi : Member g o i)
    (fit : ∀ i, f i < 2^d) (e : Standings.Aligned d f (Assignment.slots rs)) :
    let w := tape c o a rs
    let u := invoice rs i (Standings.roster g c a d f)
    w.length - Standings.rLeft g w i = 1 + u.relay ∧
    Standings.dLeft g w i = 1 + u.live := by
  have l := availableCover (g:=g) (a:=a) (z.apart i hi.1 hi.2)
  obtain ⟨r,b⟩ := repeated z hi l linked (Standings.loaded fit) e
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

open Program.StreamingReady Pipeline

variable {depth height : Nat} {b0 : Inhibit.Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
  {start : Nat} {claim : ι → Nat → Nat → Nat → Prop}

theorem physical (z : Roles g c o) (fit : ∀ i, f i < 2^d)
    (e : Standings.Aligned d f (Assignment.slots rs))
    (native : Standings.Valid g c (Assignment.main c a rs) claim)
    (v : Standings.Connected b0 g meter rx policy start d rs.length (tape c o a rs)) :
    Standings.Delivers b0 g (Assignment.everyone c o) rx policy start d rs.length
      (Standings.roster g c a d f) (fun i n r u => if o i then
        let y := invoice rs i (Standings.roster g c a d f)
        n-r = 1+y.relay ∧ u = 1+y.live
        else claim i n r u) := by
  apply Assignment.physical z fit e _ v
  intro i hi
  cases j : o i
  · have m : Member g c i := ⟨hi.1,by simpa [Assignment.everyone,j] using hi.2⟩
    have p := Assignment.preserved (a:=a) (rs:=rs) z m
    simp only [Assignment.priceAt,Standings.record,Prod.mk.injEq] at p
    rw [p.1,p.2.1,p.2.2]
    exact native i m
  · exact cost z ⟨hi.1,j⟩ fit e

end Pinwheel.Collective.Listen
