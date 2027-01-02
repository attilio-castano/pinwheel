import Pinwheel.Collective.StandingsRoster

/-! Recover a sorted prefix from pulse pairs alone. A missing winner differs from a winner of zero. -/
namespace Pinwheel.Collective.Standings

open Duplex (Action Pair States Phase Offer payD payR vote next play off offers initial full empty)
open Inhibit (Group Counter plus)

variable {ι : Type} {g : Group ι} {s : States ι} {u : Action ι} {w v : List (Action ι)}
  {i j : ι} {k n m t x y z : Nat}
variable {a b c h : Field ι} {p q : Column ι} {xs ys : List (Column ι)}
  {zs : List Nat}
variable {f : ι → Nat} {d : Nat} {rs : List (List (Column ι))}

def body (c : Field ι) (rs : List (List (Column ι))) := rs.flatMap (roundSlots c)

def tape (c a : Field ι) (rs : List (List (Column ι))) := load c a :: body c rs

/-- There is a load first. Read only d right samples and the following left sample per round. -/
def read (d : Nat) : Nat → List Pair → List Nat
  | 0,_ => []
  | k+1,ws =>
    let rest := ws.drop d
    let tail := read d k rest.tail
    if (rest.headD empty).left then Radix.value ((ws.take d).map Pair.right)::tail else tail

def decode (d k : Nat) (ws : List Pair) := read d k ws.tail

def chunk (g : Group ι) (c : Field ι) (s : States ι) (xs : List (Column ι)) :=
  (result g c s xs).words ++ [closing g c s xs]

def future (g : Group ι) (c : Field ι) (s : States ι) (rs : List (List (Column ι))) :=
  play g s (body c rs)

theorem Aligned.cons (h : Aligned d f (xs::rs)) : Same d f xs ∧ Aligned d f rs := by
  simp [Aligned] at h ⊢
  exact h

theorem lengths (e : Aligned d f rs) :
    (body c rs).length = rs.length*(d+1) := by
  induction rs
  · simp [body]
  rename_i xs rs ih
  obtain ⟨a,h⟩ := e.cons
  rw [body,List.flatMap_cons,List.length_append,←body,ih h]
  rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
  simp [roundSlots,scan,a.1]

theorem forward : future g c s (xs::rs) =
    Duplex.chain (play g s (roundSlots c xs)) (future g c (out g c s xs) rs) := by
  unfold future body
  rw [List.flatMap_cons,Duplex.concat,playRound.1]

theorem words : (future g c s (xs::rs)).words =
    chunk g c s xs ++ (future g c (out g c s xs) rs).words := by
  rw [forward,Duplex.chain,playRound.2,chunk]

theorem readOne (ws : List Pair) (e : Same d f xs) :
    read d (k+1) (chunk g c s xs ++ ws) = if (closing g c s xs).left
      then best g c s xs :: read d k ws else read d k ws := by
  have len : (result g c s xs).words.length = d := by
    simpa [answers,e.1] using size (xs:=xs) (g:=g) (c:=c) (s:=s)
  rw [read,chunk,List.append_assoc,←len,List.drop_left,List.take_left]
  simp [best,answers]

theorem Table.draw (t : Table g c s f zs) (e : Aligned d f rs) :
    read d rs.length (future g c s rs).words = zs.take rs.length := by
  induction rs generalizing s zs
  · simp [read]
  rename_i xs rs ih
  obtain ⟨a,h⟩ := e.cons
  rw [List.length_cons,words,readOne _ a,ih (t.shift a) h]
  cases zs
  · simp [report,t.absent]
  · simp [report,t.on,t.max a]

theorem sorted (fit : ∀ i, f i < 2^d) (e : Aligned d f rs) :
    decode d rs.length (play g initial (tape c a rs)).words =
      (roster g c a d f).take rs.length := by
  exact (loaded fit).draw e

theorem Table.residual (t : Table g c s f zs) (e : Aligned d f rs) :
    Table g c (future g c s rs).finish f (zs.drop rs.length) := by
  induction rs generalizing s zs
  · exact t
  rename_i xs rs ih
  obtain ⟨a,h⟩ := e.cons
  rw [List.length_cons,forward,Duplex.chain,←List.drop_tail]
  exact ih (t.shift a) h

end Pinwheel.Collective.Standings
