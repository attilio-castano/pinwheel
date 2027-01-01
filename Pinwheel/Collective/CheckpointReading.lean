import Pinwheel.Collective.CheckpointPacket

/-! Totals from sorting, final eligibility and the two local timers in a single execution. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}

def assembled (g : List ι) (c o a : Field ι) (rs : List (List (Entry ι))) :=
  play g initial (tape c o a rs)

def status (g : List ι) (c a : Field ι) (d : Nat) (f : ι → Nat)
    (rs : List (List (Entry ι))) (i : ι) :=
  book i rs (Standings.roster g c a d f)

theorem width (e : Standings.Aligned d f (slots rs)) :
    (tape c o a rs).length = Standings.slots d rs.length := by
  simp [tape,len c e,Standings.slots]

theorem publicTrace (z : Roles g c o) :
    (assembled g c o a rs).words = (play g initial (standard c a rs)).words := by
  have w := (shield (es:=circuit rs) z (Assignment.linked (a:=a))).words
  unfold run base Standings.enter at w
  rw [plain] at w
  simp [assembled,tape,standard,Standings.tape,play,w]

theorem priceAt (z : Roles g c o) (hi : Member g c i) :
    Assignment.priceAt g (tape c o a rs) i = Assignment.priceAt g (standard c a rs) i := by
  have e := shield (es:=circuit rs) z (Assignment.linked (a:=a))
  have r := e.r i hi.1 (z.native hi)
  have d := e.d i hi.1 (z.native hi)
  unfold run base Standings.enter at r d
  rw [plain] at r d
  simp only [Assignment.priceAt,Standings.record,Standings.rLeft,Standings.dLeft]
  simp only [tape,standard,Standings.tape,play,Duplex.payR,Duplex.payD,r,d,List.length_cons,
    List.length_map]
  rw [←plain,List.length_map]

theorem finalState (z : Roles g c o) (hi : Member g o i)
    (fit : ∀ i, f i < 2^d) (e : Standings.Aligned d f (slots rs)) :
    let x := assembled g c o a rs
    let v := status g c a d f rs i
    phase x.finish i v.pass ∧ x.relayHits i = 1+v.paid ∧
    x.detectorHits i + v.unspent = rs.length*(d+1) := by
  have l := Assignment.availableCover (g:=g) (a:=a) (z.apart i hi.1 hi.2)
  obtain ⟨u,b,w⟩ := account z hi Assignment.linked l (Standings.loaded fit) e
  have v : (off (next g (load c a) initial i)).toNat = 0 := by
    rw [show next g (load c a) initial i = .live from l]
    rfl
  refine ⟨u,?_,?_⟩
  · exact congrArg (1+·) b
  · simp only [assembled,tape,play,Duplex.payD,v,Nat.zero_add]
    exact w

theorem prices (z : Roles g c o) (hi : Member g o i)
    (fit : ∀ i, f i < 2^d) (e : Standings.Aligned d f (slots rs)) :
    let w := tape c o a rs
    let v := status g c a d f rs i
    w.length - Standings.rLeft g w i = 1+v.paid ∧
    Standings.dLeft g w i = 1+v.unspent := by
  obtain ⟨_,b,u⟩ := finalState (a:=a) z hi fit e
  have h := (Duplex.price g initial (tape c o a rs) i).1
  dsimp only
  rw [Standings.rLeft,Nat.sub_sub_self h,Standings.dLeft,width e,Standings.slots]
  refine ⟨b,?_⟩
  unfold assembled at u
  omega

end Pinwheel.Collective.Checkpoint
