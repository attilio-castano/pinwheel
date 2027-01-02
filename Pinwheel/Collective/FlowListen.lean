import Pinwheel.Collective.FlowHubRate
import Pinwheel.Collective.FlowFourRead

/-! Select an early vote, a late vote or their conjunction inside a longer
program. Record both the intermediate observation and what the next stage can use. -/
namespace Pinwheel.Collective.Flow.Listen

open Duplex Screen

variable {ι : Type} {g : List ι} {s u y : Pool ι} {w a : List (Action ι)}
  {x d : Mask ι} {j t : Nat} {v : Bool}

inductive Test where
  | early | late | both

def Test.bit : Test → Pair → Bool
  | .early, x => x.left
  | .late, x => x.right
  | .both, x => x.left && x.right

def Test.mask (q : Test) (j t : Nat) : Pair :=
  if t = j then
    match q with
    | .early => ⟨true,false⟩
    | .late => ⟨false,true⟩
    | .both => ⟨true,true⟩
  else empty

variable {q : Test}

def answerAt (q : Test) (xs : List Pair) (j : Nat) (v : Bool) :=
  ∃ z, xs[j]? = some z ∧ q.bit z = v

abbrev lateAt := answerAt .late

def Gives (g : List ι) (s : Pool ι) (w : List (Action ι)) (y : Pool ι) (j : Nat) (v : Bool)
    (q : Test := .late) :=
  ∃ r, Realizes g s w r ∧ r.finish = y ∧ answerAt q r.words j v

theorem Gives.moves (h : Gives g s w y j v q) : Moves g s w y := by
  obtain ⟨_,e,p,_⟩ := h
  exact ⟨_,e,p⟩

theorem Gives.prefix (h : Gives g s w y j v q) (k : Moves g u a s) :
    Gives g u (a++w) y (a.length+j) v q := by
  obtain ⟨b,e,rfl⟩ := k
  obtain ⟨r,l,o,z,d,c⟩ := h
  refine ⟨_,e.thenDo l,o,z,?_,c⟩
  simp [append,←e.size,List.getElem?_append_right,d]

theorem Gives.suffix (h : Gives g s w y j v q) (k : Moves g y a u) :
    Gives g s (w++a) u j v q := by
  obtain ⟨r,e,rfl,z,d,c⟩ := h
  obtain ⟨b,l,o⟩ := k
  refine ⟨_,e.thenDo l,o,z,?_,c⟩
  have m : j < r.words.length := (List.getElem?_eq_some_iff.mp d).choose
  simpa [append,List.getElem?_append_left m] using d

theorem untouched (k : j < t) (xs : List Pair) (q : Test := .late) :
    total (q.mask j) t xs = xs.length := by
  induction xs generalizing t
  · rfl
  rename_i b xs ih
  have h : q.mask j t = empty := if_neg (by omega)
  rw [total,h,ih (by omega)]
  simp [meets,empty,Nat.add_comm]

theorem total_at {xs : List Pair} (d : answerAt q xs j v) :
    total (q.mask (t+12*j)) t xs + 1 = xs.length + v.toNat := by
  obtain ⟨z,k,rfl⟩ := d
  induction xs generalizing t j
  · simp at k
  rename_i b xs ih
  cases j
  · simp at k
    subst b
    rw [total,untouched (by omega) _ q]
    cases q <;> simp [Test.mask,Test.bit,meets]
    all_goals omega
  rename_i j
  have atTail := ih (j:=j) (t:=t+12) (by simpa using k)
  have e : t+12*(j+1) = t+12+12*j := by omega
  have m : q.mask (t+12+12*j) t = empty := if_neg (by omega)
  rw [total,e,m]
  simp [meets,empty]
  omega

open Program.StreamingReady Pipeline

variable {n p : Nat} {board : Inhibit.Board p ι} {b c : Program}
  {meter : Execution p b} {rx : Execution n c}

structure Read (board : Inhibit.Board p ι) (meter : Execution p b) (rx : Execution n c)
    (g : List ι) (t : Nat) (w : List (Action ι)) (j : Nat) (activeLow : Bool := false)
    (q : Test := .late) : Prop where
  fit : Given board g t w
  clear : Duplex.Clear board g (stop t w.length) w.length
  still : Still board g (stop t w.length) w.length
  counted : CounterAt board g meter (q.mask (t+12*j)) t w
  policy : Policy meter rx t w.length (fun k => if activeLow then k+1 = w.length else k = w.length)

theorem Gives.sample {inv : Bool} (h : Gives g (forget initial) w y j v q)
    (obs : Read board meter rx g t w j inv q) :
    Cadence.Sample rx (t+1) (stamp t w.length (w.length+v.toNat-1)) (if inv then ¬v = true else v = true) := by
  obtain ⟨r,a,_,k⟩ := h
  have l := (a.physical obs.fit obs.clear obs.still obs.counted obs.policy).2.2
  have e := total_at (t:=t) k
  rw [a.size] at e
  have z : total (q.mask (t+12*j)) t r.words = w.length ↔ v = true := by
    cases v <;> simp at e ⊢ <;> omega
  have low : total (q.mask (t+12*j)) t r.words+1 = w.length ↔ ¬v = true := by
    cases v <;> simp at e ⊢ <;> omega
  rw [z,low] at l
  rwa [←e,Nat.add_sub_cancel]

theorem Gives.device (h : Gives g (forget initial) w y j v q)
    (obs : Read board meter rx g t w j false q) :
    Cadence.Sample rx (t+1) (stamp t w.length (w.length+v.toNat-1)) (v = true) := by
  exact h.sample obs

theorem Gives.low (h : Gives g (forget initial) w y j (!v) q)
    (obs : Read board meter rx g t w j true q) :
    Cadence.Sample rx (t+1) (stamp t w.length (w.length+(!v).toNat-1)) (v = true) := by
  simpa using h.sample obs

theorem early_mask (j : Nat) : Test.early.mask j = finalMask j := by
  rfl

theorem late_mask (j : Nat) : Test.late.mask j = Four.sampleMask j := by
  rfl

end Pinwheel.Collective.Flow.Listen
