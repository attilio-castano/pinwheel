import Pinwheel.Collective.SevenSplit

/-! Which single measurement can store the decision? Permit a different sensor
and decoder at each participant, chosen using its own proposal. -/
namespace Pinwheel.Collective.Seven.One

abbrev Readout := Participant → Bool → BitVec 2 → Bool
abbrev Sensor (α : Type) := Participant → Bool → BitVec 2 → α
abbrev Decode (α : Type) := Participant → Bool → α → Bool

def Solves (d : Readout) :=
  ∀ (f : Option Participant) (x sink : Participant → Bool) (raw : BitVec 2),
    (∀ i, failed f i = false → sink i = x i) → Sample bank sink raw →
    ∃ v, Valid (failed f) x v ∧ ∀ i, failed f i = false → d i (x i) raw = v

def Enough {α} (observe : Sensor α) :=
  ∃ r : Decode α, Solves (fun i v x => r i v (observe i v x))

def onSide (a b s : Bool) := if s then b else a
abbrev Possible (i : Participant) (v a b : Bool) := v = true → onSide a b (bank i) = true
abbrev Shows (sink : Participant → Bool) (a b : Bool) :=
  (a = true ↔ ∃ j, bank j = false ∧ sink j = true) ∧
  (b = true ↔ ∃ j, bank j = true ∧ sink j = true)

def splitVote (i : Participant) (v a b : Bool) (j : Participant) :=
  if j = i then v else onSide a b (bank j)

def uniform (answer : Bool) (f : Option Participant) (j : Participant) :=
  answer || failed f j

variable {i j : Participant} {v a b : Bool} {d : Readout}

def fault (a b : Bool) : Option Participant :=
  if a = b then none else if a then some 0 else some 3

theorem bridge : ∀ i v a b, Possible i v a b →
    Shows (splitVote i v a b) a b ∧
    Shows (uniform (a && b) (fault a b)) a b ∧
    ∃ j, splitVote i v a b j = (a && b) ∧ failed (fault a b) j = false := by
  decide +kernel

theorem connect (ok : Solves d) (possible : Possible i v a b) :
    d i v (pair a b) = (a && b) := by
  obtain ⟨view,same,j,eq,good⟩ := bridge i v a b possible
  obtain ⟨u,_,all⟩ := ok none (splitVote i v a b) (splitVote i v a b) (pair a b) (fun _ _ => rfl)
    ⟨a,b,view.1,view.2,rfl⟩
  obtain ⟨w,valid,replay⟩ := ok (fault a b) (fun _ => a && b) (uniform (a && b) (fault a b)) (pair a b)
    (fun _ h => by simp [uniform,h]) ⟨a,b,same.1,same.2,rfl⟩
  have self := all i rfl
  have other := all j rfl
  rw [show splitVote i v a b i = v by simp [splitVote]] at self
  rw [eq] at other
  exact self.trans (other.symm.trans ((replay j good).trans (valid _ (fun _ _ => rfl))))

theorem forced (d : Readout) :
    Solves d ↔ ∀ i v a b, Possible i v a b → d i v (pair a b) = (a && b) := by
  constructor
  · exact fun ok _ _ _ _ => connect ok
  rintro h f x sink raw real ⟨a,b,l,r,rfl⟩
  refine ⟨a && b,?_,?_⟩
  · have obs : Sample bank sink (pair a b) := ⟨a,b,l,r,rfl⟩
    apply (seven f).valid real
    rw [← predicate]
    exact obs.read
  intro i good
  apply h
  intro yes
  have on := (real i good).trans yes
  cases side : bank i
  · exact l.mpr ⟨i,side,on⟩
  exact r.mpr ⟨i,side,on⟩

theorem isolate {α} (s : Sensor α) : Enough s ↔
    ∀ i v a b, Possible i v a b →
      (s i v (pair a b) = s i v (pair true true) ↔ (a && b) = true) := by
  constructor
  · rintro ⟨r,ok⟩ i v a b poss
    constructor
    · intro eq
      have same := connect ok (i := i) (v := v) (a := true) (b := true)
        (by simp [Possible,onSide])
      rw [← connect ok poss,eq]
      exact same
    intro e
    obtain ⟨rfl,rfl⟩ := (Bool.and_eq_true _ _).mp e
    rfl
  intro h
  classical
  refine ⟨fun i v raw => decide (raw = s i v (pair true true)), (forced _).mpr ?_⟩
  intro i v a b poss
  simp [h i v a b poss]

theorem bit (s : Readout) : Enough s ↔
    ∀ i v, ∃ high : Bool, ∀ a b, Possible i v a b →
      s i v (pair a b) = (if a && b then high else !high) := by
  rw [isolate]
  constructor
  · intro h i v
    refine ⟨s i v (pair true true),fun a b poss => ?_⟩
    have eq := h i v a b poss
    exact (by decide +kernel :
      ∀ x y z : Bool, (x = y ↔ z = true) → x = (if z then y else !y)) _ _ _ eq
  intro h i v a b poss
  obtain ⟨high,ok⟩ := h i v
  rw [ok a b poss,ok true true (by simp [Possible,onSide])]
  cases a <;> cases b <;> simp

theorem unique (s : BitVec 2 → Bool) :
    Enough (fun _ _ => s) ↔ s = test.matches ∨ s = fun x => !test.matches x := by
  rw [bit]
  constructor
  · intro h
    obtain ⟨high,ok⟩ := h 0 false
    have eq (a b) := ok a b (by simp [Possible])
    have rep : ∀ x, ∃ a b, x = pair a b := by decide +kernel
    cases high
    · right
      funext x
      obtain ⟨a,b,rfl⟩ := rep x
      rw [eq,predicate]
      cases a <;> cases b <;> rfl
    left
    funext x
    obtain ⟨a,b,rfl⟩ := rep x
    rw [eq,predicate]
    cases a <;> cases b <;> rfl
  rintro (rfl|rfl) i v
  · refine ⟨true,fun a b _ => ?_⟩
    rw [predicate]
    cases a <;> cases b <;> rfl
  refine ⟨false,fun a b _ => ?_⟩
  simp only [predicate]
  cases a <;> cases b <;> rfl

theorem comparator : Solves (fun _ _ => test.matches) := by
  rw [forced]
  exact fun _ _ a b _ => predicate a b

end Pinwheel.Collective.Seven.One
