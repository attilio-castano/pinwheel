import Pinwheel.Collective.FlowHorizonCell
import Pinwheel.Collective.FlowGuard

/-! A sending group with a live register, and a bank of listeners.
Sources keep their bits. Either the source roster or private offers
can carry the data. B is silent in the last slot. -/
namespace Pinwheel.Collective.Flow.Horizon

open Duplex
open Screen (Mask nobody everybody enroll)

variable {ι : Type} {g : List ι} {x : Mask ι} {t k j : Nat} {v : ι → Offer}
  {l : List (ι → Offer)} {s : Pool (ι ⊕ Address t)}
  {i : ι} {a : Address t} {b : Bool}

def ports (t : Nat) : List (Address t) :=
  (List.finRange t).map Sum.inl ++ (List.finRange (t-1)).map Sum.inr

def layout (g : List ι) (t : Nat) : List (ι ⊕ Address t) :=
  g.map Sum.inl ++ (ports t).map Sum.inr

def side (a : Address t) := a.isRight
def pos (a : Address t) : Nat := a.elim Fin.val Fin.val

def hush (more : Bool) (x : Offer) :=
  if !more && x == .right then Offer.silent else x

def sendAt (t k : Nat) (v : ι → Offer) (more : Bool) : Action (ι ⊕ Address t) :=
  ⟨Sum.elim (hush more ∘ v) (fun _ => .silent),
   Sum.elim (fun _ => empty) (fun a => listen (side a) (pos a) k),retain more⟩

def code (t : Nat) : Nat → List (ι → Offer) → List (Action (ι ⊕ Address t))
  | _, [] => []
  | k, v::vs => sendAt t k v (!vs.isEmpty) :: code t (k+1) vs

def choice (g : List ι) (x : Mask ι) (v : ι → Offer) : Pair :=
  ⟨g.any fun i => x i && v i == .left, g.any fun i => x i && v i == .right⟩

def Source (s : Pool (ι ⊕ Address t)) (x : Mask ι) :=
  ∀ i, s (.inl i) = bitState (x i)

theorem port_count : (layout g t).length = g.length+t+(t-1) := by
  simp [layout,ports,Nat.add_assoc]

theorem in_port (a : Address t) : a ∈ ports t := by
  cases a <;> simp [ports]

theorem duration_code : (code t k l).length = l.length := by
  induction l generalizing k
  · rfl
  rename_i v vs ih
  rw [code,List.length_cons,ih,List.length_cons]

theorem ordered : Valid (code t k l) := by
  induction l generalizing k
  · simp [code,Valid]
  rename_i v vs ih
  rw [code,valid_cons]
  exact ⟨.inl rfl,ih⟩

theorem Source.keep (u : Source s x) :
    Source (step (layout g t) (sendAt t k v b) s) x := by
  intro i
  rw [step,u i]
  cases x i <;> simp [bitState,advance,sendAt,retain,empty]

theorem Source.hear (u : Source s x) :
    answers (layout g t) (sendAt t k v b) s = active (choice g x v) b := by
  have tx (i) : send (sendAt t k v b) s (.inl i) = if x i then hush b (v i) else .silent := by
    simp [Flow.send,sendAt,u i,free,bitState]
  have rx (a) : send (sendAt t k v b) s (.inr a) = .silent := by simp [Flow.send,sendAt]
  simp only [answers,layout,List.any_append,List.any_map,Function.comp_def,tx,rx]
  have left (i) : ((if x i then hush b (v i) else .silent) == .left) =
      (x i && v i == .left) := by
    cases x i <;> cases v i <;> cases b <;> rfl
  have right (i) : ((if x i then hush b (v i) else .silent) == .right) =
      (x i && v i == .right && b) := by
    cases x i <;> cases v i <;> cases b <;> rfl
  simp only [left,right,active,choice]
  cases b <;> simp

theorem Source.saved (u : Source s x) :
    Source (finish (layout g t) s (code t k l)) x := by
  induction l generalizing k s
  · exact u
  rename_i v vs ih
  rw [code,finish_cons]
  exact ih u.keep

theorem Source.written (u : Source s x) :
    finish (layout g t) s (code t k l) (.inr a) =
      cell (side a) (pos a) k (s (.inr a)) (l.map (choice g x)) := by
  induction l generalizing k s
  · rfl
  rename_i v vs ih
  rw [code,finish_cons,ih u.keep,List.map_cons,cell]
  rw [step,u.hear]
  simp [sendAt]

theorem input {m : Mask (Address t)} :
    Source (enroll (Sum.elim x m)) x := by
  intro i
  cases e : x i <;> simp [enroll,Screen.showAt,nobody,bitState,e]

theorem awake {a : Address t} :
    enroll (Sum.elim x everybody) (.inr a) = .ready := by
  rfl

theorem written (a : Address t) :
    finish (layout g t) (enroll (Sum.elim x everybody)) (code t 0 l) (.inr a) =
      bitState (reading t (snapshot (l.map (choice g x))) a) := by
  rw [input.written,awake]
  have e := record (d:=side a) (k:=0) (i:=pos a) (xs:=l.map (choice g x))
  rw [Nat.zero_add] at e
  rw [e]
  cases a <;> simp [side,pos,reading,held,sample,bitState] <;> grind

theorem handoff :
    Moves (layout g t) (enroll (Sum.elim x everybody)) (code t 0 l)
      (enroll (Sum.elim x (reading t (snapshot (l.map (choice g x)))))) := by
  apply ordered_move ordered
  funext a
  cases a
  · rename_i i
    exact (input.saved i).trans (input i).symm
  rename_i a
  rw [written]
  simp [enroll,Screen.showAt,nobody,bitState]

end Pinwheel.Collective.Flow.Horizon
