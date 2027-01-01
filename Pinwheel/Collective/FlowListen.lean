import Pinwheel.Collective.FlowHubRate
import Pinwheel.Collective.FlowFourRead

/-! Select a late vote inside a longer program. Record both the
intermediate observation and what the next program is allowed to use. -/
namespace Pinwheel.Collective.Flow.Listen

open Duplex Screen

variable {ι : Type} {g : List ι} {s u y : Pool ι} {w a : List (Action ι)}
  {x d : Mask ι} {j t : Nat} {v : Bool}

def lateAt (xs : List Pair) (j : Nat) (v : Bool) :=
  ∃ z, xs[j]? = some z ∧ z.right = v

def Gives (g : List ι) (s : Pool ι) (w : List (Action ι)) (y : Pool ι) (j : Nat) (v : Bool) :=
  ∃ r, Realizes g s w r ∧ r.finish = y ∧ lateAt r.words j v

theorem Gives.moves (h : Gives g s w y j v) : Moves g s w y := by
  obtain ⟨_,e,p,_⟩ := h
  exact ⟨_,e,p⟩

theorem Gives.prefix (h : Gives g s w y j v) (k : Moves g u a s) :
    Gives g u (a++w) y (a.length+j) v := by
  obtain ⟨b,e,rfl⟩ := k
  obtain ⟨r,l,o,z,d,c⟩ := h
  refine ⟨_,e.thenDo l,o,z,?_,c⟩
  simp [append,←e.size,List.getElem?_append_right,d]

theorem Gives.suffix (h : Gives g s w y j v) (k : Moves g y a u) :
    Gives g s (w++a) u j v := by
  obtain ⟨r,e,rfl,z,d,c⟩ := h
  obtain ⟨b,l,o⟩ := k
  refine ⟨_,e.thenDo l,o,z,?_,c⟩
  have m : j < r.words.length := (List.getElem?_eq_some_iff.mp d).choose
  simpa [append,List.getElem?_append_left m] using d

theorem untouched (k : j < t) (xs : List Pair) : total (Four.sampleMask j) t xs = xs.length := by
  induction xs generalizing t
  · rfl
  rename_i b xs ih
  have h : Four.sampleMask j t = empty := if_neg (by omega)
  rw [total,h,ih (by omega)]
  simp [meets,empty,Nat.add_comm]

theorem total_at {xs : List Pair} (d : lateAt xs j v) :
    total (Four.sampleMask (t+12*j)) t xs + 1 = xs.length + v.toNat := by
  obtain ⟨z,k,rfl⟩ := d
  induction xs generalizing t j
  · simp at k
  rename_i b xs ih
  cases j
  · simp at k
    subst b
    rw [total,untouched (by omega)]
    simp [Four.sampleMask,meets]
    omega
  rename_i j
  have q := ih (j:=j) (t:=t+12) (by simpa using k)
  have e : t+12*(j+1) = t+12+12*j := by omega
  have m : Four.sampleMask (t+12+12*j) t = empty := if_neg (by omega)
  rw [total,e,m]
  simp [meets,empty]
  omega

open Program.StreamingReady Pipeline

variable {n p : Nat} {board : Inhibit.Board p ι} {b c : Program}
  {meter : Execution p b} {rx : Execution n c}

structure Read (board : Inhibit.Board p ι) (meter : Execution p b) (rx : Execution n c)
    (g : List ι) (t : Nat) (w : List (Action ι)) (j : Nat) (activeLow : Bool := false) : Prop where
  fit : Given board g t w
  clear : Duplex.Clear board g (stop t w.length) w.length
  still : Still board g (stop t w.length) w.length
  counted : CounterAt board g meter (Four.sampleMask (t+12*j)) t w
  policy : Policy meter rx t w.length (fun k => if activeLow then k+1 = w.length else k = w.length)

theorem Gives.sample {inv : Bool} (h : Gives g (forget initial) w y j v)
    (q : Read board meter rx g t w j inv) :
    Cadence.Sample rx (t+1) (stamp t w.length (w.length+v.toNat-1)) (if inv then ¬v = true else v = true) := by
  obtain ⟨r,a,_,k⟩ := h
  have l := (a.physical q.fit q.clear q.still q.counted q.policy).2.2
  have e := total_at (t:=t) k
  rw [a.size] at e
  have z : total (Four.sampleMask (t+12*j)) t r.words = w.length ↔ v = true := by
    cases v <;> simp at e ⊢ <;> omega
  have low : total (Four.sampleMask (t+12*j)) t r.words+1 = w.length ↔ ¬v = true := by
    cases v <;> simp at e ⊢ <;> omega
  rw [z,low] at l
  rwa [←e,Nat.add_sub_cancel]

theorem Gives.device (h : Gives g (forget initial) w y j v) (q : Read board meter rx g t w j) :
    Cadence.Sample rx (t+1) (stamp t w.length (w.length+v.toNat-1)) (v = true) := by
  exact h.sample q

theorem Gives.low (h : Gives g (forget initial) w y j (!v)) (q : Read board meter rx g t w j true) :
    Cadence.Sample rx (t+1) (stamp t w.length (w.length+(!v).toNat-1)) (v = true) := by
  simpa using h.sample q

end Pinwheel.Collective.Flow.Listen
