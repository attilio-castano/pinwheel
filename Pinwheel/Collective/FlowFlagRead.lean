import Pinwheel.Collective.FlowFlag
import Pinwheel.Collective.FlowMark

/-! Every Boolean predicate with zero extra sites and a non-destructive
query. Subtract the answer at the empty input before compilation,
then add it back in the existing final table. -/
namespace Pinwheel.Collective.Flow.Screen

open Duplex Colors Polarity

variable {n : Nat} {f : SetOf n → Bool} {z : SetOf n} {b : Bool}

def offset (f : SetOf n → Bool) (z : SetOf n) := f z ^^ f nobody
def predict (f : SetOf n → Bool) := translate (table (offset f ∘ opposite))
def prefixCode (f : SetOf n → Bool) (z : SetOf n) := seed z :: predict f
def releaseB (n : Nat) : List (Action (Fin n)) := [rest flush]
def readCode (f : SetOf n → Bool) (z : SetOf n) :=
  markAt (prefixCode f z) everybody (releaseB n)

def decideAt (f : SetOf n → Bool) (m : Nat) :=
  (m = (predict f).length+3) ↔ f nobody = false

theorem prepare (h : 0 < n) :
    Moves (List.finRange n) (forget initial) (prefixCode f z) (flag z (offset f z)) := by
  have e : List.finRange n ≠ [] := List.ne_nil_of_mem (List.mem_finRange ⟨0,h⟩)
  have a : (fun i => bitState (z i)) = enroll z := by
    funext i
    simp [bitState,enroll,showAt,nobody]
  have m := seeded z e
  rw [a] at m
  exact m.trans program

theorem restore : Moves (List.finRange n) (flag z b) (releaseB n) (enroll z) := by
  apply ordered_move (valid_cons.mpr ⟨.inl rfl,by simp [Valid]⟩)
  funext i
  change step _ (rest flush) (flag z b) i = _
  rw [step_flush]
  cases b <;> simp [flag,enroll,blocked,showAt,nobody,everybody] <;> grind

theorem read_flag : any (List.finRange n) (flag z (offset f z)) everybody = offset f z := by
  cases e : offset f z
  · simp [←Bool.not_eq_true,any_iff,flag,blocked,showAt,everybody] <;> grind
  have a : ∃ i, z i = true := by
    apply Classical.byContradiction
    intro q
    have y : z = nobody := funext fun j => Bool.eq_false_iff.mpr fun h => q ⟨j,h⟩
    simp [y,offset] at e
  obtain ⟨i,h⟩ := a
  exact any_iff.mpr ⟨i,List.mem_finRange _,by simp [flag,enroll,showAt,h,nobody],rfl⟩

theorem reads : decideAt f ((predict f).length+2+(offset f z).toNat) ↔ f z = true := by
  rw [decideAt,offset]
  cases f z <;> cases f nobody <;> simp

theorem bound : (readCode f z).length ≤ 3*2^n+4 := by
  have u := duration (f:=offset f ∘ opposite)
  simp [readCode,prefixCode,markAt,releaseB,predict]
  omega

open Program.StreamingReady Pipeline

variable {a d t : Nat} {board : Inhibit.Board a (Fin n)}
  {p v : Program} {h : Execution a p} {rx : Execution d v}

theorem device (nz : 0 < n)
    (fit : Given board (List.finRange n) t (readCode f z))
    (cl : Duplex.Clear board (List.finRange n) (stop t (readCode f z).length) (readCode f z).length)
    (st : Still board (List.finRange n) (stop t (readCode f z).length) (readCode f z).length)
    (meter : CounterAt board (List.finRange n) h
      (finalMask (t+12*(prefixCode f z).length)) t (readCode f z))
    (q : Policy h rx t (readCode f z).length (decideAt f)) :
    Moves (List.finRange n) (forget initial) (readCode f z) (enroll z) ∧
    Cadence.Sample rx (t+1)
      (stamp t (readCode f z).length ((predict f).length+2+(offset f z).toNat)) (f z = true) := by
  obtain ⟨m,u,endState,k⟩ := (prepare (z:=z) (f:=f) nz).mark restore everybody t
  rw [read_flag,prefixCode,List.length_cons,show (releaseB n).length = 1 by rfl] at k
  refine ⟨⟨m,u,endState⟩,?_⟩
  have y := (u.physical fit cl st meter q).2.2
  rw [show (prefixCode f z).length = (predict f).length+1 by rfl,k,reads] at y
  exact y

end Pinwheel.Collective.Flow.Screen
