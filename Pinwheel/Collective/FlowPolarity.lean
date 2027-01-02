import Pinwheel.Collective.FlowChorus
import Pinwheel.Collective.FlowMove
import Pinwheel.Collective.FlowBatch

/-! Cross from 5 into 6 to negate an arbitrary register upon silence.
One temporary site. No permanent speaker, duplicate bit or host read. -/
namespace Pinwheel.Collective.Flow.Polarity

open Duplex Chorus

variable {I : Type} {l : List I} {x s : I → Bool} {q t : Bool}

def group (l : List I) := l.map some ++ [none]

def load (x : I → Bool) : Option I → Bool
  | some i => x i
  | none => true

def store (x : I → Bool) := fun j => bitState (load x j)

def push (s : I → Bool) : Action (Option I) :=
  ⟨fun j => if j.any s then .right else .silent,fun _ => ⟨false,true⟩,full⟩

def echo : Action (Option I) :=
  ⟨fun j => if j.isNone then .right else .silent,fun _ => empty,⟨false,true⟩⟩

def write : Action (Option I) :=
  ⟨fun _ => .left,fun j => ⟨j.isSome,false⟩,empty⟩

def act (s : I → Bool) := [push s,echo,write]

def yes (l : List I) (x s : I → Bool) := l.any fun i => x i && s i

def last (l : List I) (x : I → Bool) (q : Bool) := !q || l.any fun i => !x i

def result (x : I → Bool) (q : Bool) := fun i => x i == q

def apply (l : List I) (x s : I → Bool) := result x (yes l x s)

def vote₁ (x s : I → Bool) (j : Option I) : Offer :=
  if j.any (fun i => x i && s i) then .right else .silent

def vote₂ (q : Bool) (j : Option I) : Offer :=
  if j.isNone && !q then .right else .silent

def vote₃ (x : I → Bool) (q : Bool) (j : Option I) : Offer :=
  if load x j != q then .left else .silent

def predict (x s : I → Bool) (q t : Bool) : List (Cue (Option I)) :=
  [⟨push s,⟨false,q⟩,vote₁ x s⟩,⟨echo,⟨false,!q⟩,vote₂ q⟩,⟨write,⟨t,false⟩,vote₃ x q⟩]

def atBit (a b q t : Bool) :=
  localRun (encode (store (fun _ : Unit => a)))
    (predict (fun _ => a) (fun _ => b) q t) (some ())

def aux (q t : Bool) :=
  localRun (encode (store (fun _ : Unit => false)))
    (predict (fun _ => false) (fun _ => false) q t) none

theorem bit (a b q t : Bool) (k : a ≠ q → t = true) :
    let m := atBit a b q t
    m.valid = true ∧ hold m.finish = bitState (a == q) ∧
    m.relay = (a && b).toNat + (a != q).toNat ∧ m.detector = 1 + (!a || q).toNat := by
  cases a <;> cases b <;> cases q <;> cases t <;> first | decide +kernel | exact False.elim (by grind)

theorem temporary (q t : Bool) :
    let m := aux q t
    m.valid = true ∧ m.finish = .live ∧ m.relay = 2*(!q).toNat ∧ m.detector = 2*q.toNat := by
  cases q <;> cases t <;> decide +kernel

theorem project_data (i : I) :
    localRun (encode (store x)) (predict x s q t) (some i) = atBit (x i) (s i) q t := by
  rfl

theorem project_aux : localRun (encode (store x)) (predict x s q t) none = aux q t := by
  rfl

theorem checked : Checked (act s) := by
  exact .inr ⟨[],push s,[echo,write],rfl,by simp [Valid],.inl rfl,
    fun j => by simp [push]; split <;> decide⟩

theorem first_join : join (group l) (vote₁ x s) = ⟨false,yes l x s⟩ := by
  simp [group,join,yes,vote₁,Function.comp_def]
  grind

theorem second_join : join (group l) (vote₂ q) = ⟨false,!q⟩ := by
  cases q <;> simp [group,join,vote₂,Function.comp_def]

theorem third_join : join (group l) (vote₃ x q) = ⟨last l x q,false⟩ := by
  cases q <;> simp [group,join,vote₃,last,load,Function.comp_def]
  all_goals grind

theorem closing (h : Covers l) (i : I) : x i ≠ q → last l x q = true := by
  have := h i
  simp [last]
  grind

theorem valid (h : Covers l) :
    Agrees (group l) (encode (store x))
      (predict x s (yes l x s) (last l x (yes l x s))) := by
  constructor
  · simp [predict,first_join,second_join,third_join]
  rintro (_|i)
  · rw [project_aux]; exact (temporary _ _).1
  rw [project_data]
  exact (bit _ _ _ _ (closing h i)).1

theorem move (h : Covers l) :
    Moves (group l) (store x) (act s) (store (apply l x s)) := by
  refine ⟨_,(valid (x:=x) (s:=s) h).realizes checked,?_⟩
  funext j
  cases j with
  | none => simp only [receipt,project_aux,(temporary _ _).2.1]; rfl
  | some i => simp only [receipt,project_data]; exact (bit _ _ _ _ (closing h i)).2.1

theorem complement (h : Covers l) (x : I → Bool) :
    ∃ m, Realizes (group l) (store x) (act (fun _ => false)) m ∧
      m.finish = store (fun i => !x i) ∧
      m.words = [empty,⟨false,true⟩,⟨true,false⟩] := by
  let s := fun _ : I => false
  have e : yes l x s = false := by simp [yes,s]
  obtain ⟨m,r,a⟩ := move (x:=x) (s:=s) h
  refine ⟨m,r,?_,?_⟩
  · rw [a,apply,e]
    congr 1
    funext i
    simp [result]
  have z := (valid (x:=x) (s:=s) h).result
  rw [show m = _ from (r _ decode_encode).symm.trans z,e]
  rfl

end Pinwheel.Collective.Flow.Polarity
