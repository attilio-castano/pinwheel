import Pinwheel.Collective.ListenParity

/-! Determine each selective listener's charges from the winning bits alone. -/
namespace Pinwheel.Collective.Listen

open Assignment (level score Pulse filtered Roles Linked run replay round marks)
open Standings (Field Member Live Column enter)
open Duplex (States play initial off offers)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i : ι} {f : ι → Nat}
  {ps : List (Pulse ι)} {rs : List (List (Pulse ι))} {bs ms cs : List Bool} {d k n m : Nat}
  {xs : List (Field ι)} {zs : List Nat}

def encode : Nat → Nat → List Bool
  | 0,_ => []
  | d+1,x =>
    if 2^d ≤ x then true :: encode d (x-2^d)
    else false :: encode d x

def checks (ps : List (Pulse ι)) (i : ι) := ps.map (fun p => p.test i)

structure Bill where
  relay : Nat
  live : Nat
  deriving Repr, DecidableEq

def quoteFor (bs ms cs : List Bool) :=
  Bill.mk (score cs (halt bs ms)) (halt bs ms)

def bill (ps : List (Pulse ι)) (i : ι) (y : Nat) :=
  quoteFor (encode ps.length y) (checks ps i) (marks ps i)

theorem decode : encode bs.length (Radix.value bs) = bs := by
  induction bs
  · rfl
  rename_i b bs ih
  have h := Radix.fits bs
  cases b <;> simp [encode,Radix.value,ih,Nat.not_le.mpr h]

theorem identity : filtered ps i bs = bs.zipWith (· && ·) (checks ps i) := by
  simp [filtered,checks,List.zipWith_map_right]

theorem oneLabel : quoteFor (bits xs i) ms cs =
    ⟨hits xs ms cs i,whenAt xs ms i⟩ := by
  rfl

theorem observed (z : Roles g c o) (a : Linked g c o s t)
    (r : Standings.Table g c s f zs) (e : Standings.Same d f (Assignment.asks ps)) :
    encode ps.length (zs.headD 0) = Assignment.word g c o t ps := by
  rw [Assignment.rightWord z a,←Assignment.firstLevel r e,Standings.best]
  simpa [Standings.size,Assignment.asks] using decode (bs:=Standings.answers g c s (Assignment.asks ps))

theorem measured (z : Roles g c o) (hi : Member g o i) (l : Live t i)
    (a : Linked g c o s t) (r : Standings.Table g c s f zs)
    (e : Standings.Same d f (Assignment.asks ps)) :
    let x := run g c o t (round ps)
    let u := bill ps i (zs.headD 0)
    Live x.finish i ∧ x.relayHits i = u.relay ∧ x.detectorHits i + u.live = d + 1 := by
  have paid := Assignment.roundPay (ps:=ps) z hi l
  dsimp only [bill,quoteFor]
  rw [observed z a r e,←Assignment.beginWith e]
  simpa only [identity,halt,score] using paid

end Pinwheel.Collective.Listen
