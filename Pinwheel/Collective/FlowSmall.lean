import Pinwheel.Collective.FlowRigid

/-! Two direct bits. Establish a single live tag by comparing the two inputs
and their complements, retaining only A holds. -/
namespace Pinwheel.Collective.Flow

open Duplex
open Revival (Live)

namespace TwoBit

abbrev Word := Bool × Bool
abbrev Small := (Bool ⊕ Word) ⊕ Bool

def tag (x : Word) : Small := .inl (.inr x)
def aux (i : Bool) : Small := .inl (.inl i)
def dat (i : Bool) : Small := .inr i
def lo : Word := (false,false)
def ltBit : Word := (true,false)
def rtBit : Word := (false,true)
def hi : Word := (true,true)
def ports := [dat false,dat true,aux false,aux true,tag lo,tag ltBit,tag rtBit,tag hi]
def get (x : Word) (i : Bool) := if i then x.2 else x.1
def start (x : Word) : Live Small := direct _ (get x)

def compareBit (b i : Bool) : Action Small :=
  issue false false ⟨fun j => decide (j = if b then dat i else aux i),
    fun j => match j with
    | .inl (.inl k) => b && decide (i = k)
    | .inl (.inr x) => get x i != b
    | .inr _ => false⟩

def checkBits := [compareBit true false,compareBit true true,compareBit false false,compareBit false true]
def tagged (x : Word) := unary ports (start x) checkBits

variable {x y : Word} {p : Live Small} {f : Word → Word}

theorem owner : tagged x (tag y) = true ↔ y = x := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem on_wire : tag x ∈ ports := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> simp [ports,lo,ltBit,rtBit,hi]

theorem word_eq (x : Word) : x = lo ∨ x = ltBit ∨ x = rtBit ∨ x = hi := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

def waiting (x : Word) (p : Live Small) := ∀ y, p (tag y) = true ↔ y = x

def neq (f : Word → Word) (y : Word) : Small → Bool
  | .inl (.inr w) => decide (f w ≠ y)
  | _ => false

/-- Misses release all A holds. -/
def turn (f : Word → Word) (y : Word) : Action Small :=
  ⟨fun i => if neq f y i then .left else .silent, fun _ => empty, empty⟩

def matchAny (p : Live Small) (f : Word → Word) (y : Word) :=
  ports.any (fun i => p i && neq f y i)

theorem effect_turn : solo ports (turn f y) p = if matchAny p f y then p else Revival.full := by
  have e (i : Small) : ((turn f y).offer i == .left) = neq f y i := by
    cases h : neq f y i <;> simp [turn,h]
  simp only [solo,single,e]
  simp [turn,empty,matchAny]

theorem match_iff : matchAny p f y = true ↔ ∃ z, p (tag z) = true ∧ f z ≠ y := by
  simp only [matchAny,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨i,_,e,r⟩
    rcases i with ((j|z)|k) <;> simp [neq] at r
    exact ⟨z,e,r⟩
  rintro ⟨z,e,r⟩
  exact ⟨tag z,on_wire,e,decide_eq_true r⟩

theorem ready (h : waiting x p) : solo ports (turn f (f x)) p = Revival.full := by
  rw [effect_turn]
  unfold waiting at h
  apply if_neg
  rw [match_iff]
  simp only [h]
  simp

theorem skip (h : p (tag x) = true) (e : f x ≠ y) : solo ports (turn f y) p = p := by
  rw [effect_turn,if_pos (match_iff.mpr ⟨x,h,e⟩)]

def clear : Action Small :=
  issue false false ⟨fun _ => true,fun i => decide (i = dat false ∨ i = dat true)⟩

def polar (b : Bool) : Action Small :=
  issue false false ⟨fun i => decide (i = dat b),fun i => decide (i = dat (!b))⟩

def keepsTags (u : Action Small) :=
  ∀ p z, solo ports u p (tag z) = p (tag z)

theorem clear_tags : keepsTags clear := by
  intro p z
  simp [solo,single,clear,tag,dat,issue,full]
  split <;> simp

theorem polar_tags (b) : keepsTags (polar b) := by
  intro p z
  simp [solo,single,polar,tag,dat,issue,full]
  split <;> simp

theorem waiting.after {a : Action Small} (h : waiting x p) (e : keepsTags a) :
    waiting x (solo ports a p) := by
  intro z
  rw [e]
  exact h _

theorem waiting.self (h : waiting x p) : p (tag x) = true := by
  exact (h x).mpr rfl

end TwoBit

end Pinwheel.Collective.Flow
