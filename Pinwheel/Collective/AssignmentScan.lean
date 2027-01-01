import Pinwheel.Collective.AssignmentListen

/-! Read the overlap with an arbitrary mask from one relay. Its detector measures reach. -/
namespace Pinwheel.Collective.Assignment

open Standings (Field Member Column Live digit retire load enter)
open Duplex (Action Pair States Phase Offer vote next offers off play initial full)
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {c o a h : Field ι} {i j : ι} {s t : States ι}
  {p : Column ι} {d k n m x y : Nat}
variable {q : Pulse ι} {e : Event ι} {es fs : List (Event ι)}
variable {ps : List (Pulse ι)} {rs : List (List (Pulse ι))}

theorem scanning (hi : Member g o i) (l : Live t i) :
    (Live (scan g c o t ps).finish i ∨ Late (scan g c o t ps).finish i) ∧
    (scan g c o t ps).relayHits i =
      ((marks ps i).take (level (word g c o t ps))).countP id ∧
    (scan g c o t ps).detectorHits i + level (word g c o t ps) = ps.length + 1 := by
  induction ps generalizing t
  · exact ⟨.inl l,rfl,rfl⟩
  rename_i q ps ih
  rw [scanR,scanD,first,charge hi l]
  have a := nextListen (g:=g) (c:=c) (q:=q) hi l
  cases b : hears g c o t q
  · rw [b] at a
    have z : Live (after g c o t q) i := a
    obtain ⟨u,r,d⟩ := ih z
    refine ⟨u,?_,?_⟩
    · rw [r,level,if_neg (by decide)]
      change _ = ((q.marked i :: marks ps i).take _).countP id
      rw [List.take_succ_cons,List.countP_cons]
      cases q.marked i <;> simp <;> omega
    · rw [a]
      simp [off,level]
      omega
  · rw [b] at a
    have z : Late (after g c o t q) i := .inl a
    obtain ⟨u,r,d⟩ := late (g:=g) (c:=c) (o:=o) (ps:=ps) z
    refine ⟨.inr u,?_,?_⟩
    · rw [r]
      cases h : q.marked i <;> simp [marks,level,h]
    · rw [d,lateOff z]
      simp [level,Nat.add_comm]

theorem roundTape :
    run g c o t (round ps) =
      Duplex.chain (scan g c o t ps) (play g (scan g c o t ps).finish [retire c]) := by
  rw [run,round,List.map_append,Duplex.concat]
  rfl

theorem roundPay (z : Roles g c o) (hi : Member g o i) (l : Live t i) :
    let x := run g c o t (round ps)
    let y := level (word g c o t ps)
    Live x.finish i ∧ x.relayHits i = ((marks ps i).take y).countP id ∧
      x.detectorHits i + y = ps.length + 1 := by
  have b := z.apart i hi.1 hi.2
  obtain ⟨tail,r,d⟩ := scanning (g:=g) (c:=c) (ps:=ps) hi l
  have a := release (g:=g) b tail
  dsimp only
  rw [roundTape]
  refine ⟨a,?_,?_⟩
  · simp [Duplex.chain,play,Inhibit.plus,Duplex.payR,quiet b,r]
  · unfold Live at a
    simp [Duplex.chain,play,Inhibit.plus,Duplex.payD,a,off,d]

theorem scale (z : Roles g c o) (a : Linked g c o s t) :
    level (word g c o t ps) = tier ps.length (Standings.best g c s (asks ps)) := by
  rw [rightWord z a,leading,Standings.size]
  simp [Standings.best,asks]

end Pinwheel.Collective.Assignment
