import Pinwheel.Collective.FlowAlign

/-! A certificate of feedback. Propose the public word and a contribution
from each site. Check each site in isolation, then check the union of
contributions. The board is unchanged. It receives only the actions. -/
namespace Pinwheel.Collective.Flow.Chorus

open Duplex

variable {ι : Type} {g : List ι} {p : States ι} {i : ι}

structure Cue (ι : Type) where
  action : Action ι
  heard : Pair
  said : ι → Offer

structure Part where
  offer : Offer
  contact : Contact
  said : Offer

def part (i : ι) (a : Cue ι) : Part :=
  ⟨a.action.offer i,⟨a.heard,a.action.keep,a.action.drop i⟩,a.said i⟩

structure Result where
  valid : Bool
  finish : Phase
  relay : Nat
  detector : Nat

def check (s : Phase) : List Part → Result
  | [] => ⟨true,s,0,0⟩
  | a::l =>
    let q := update s a.contact.answer a.contact.keep a.contact.listen
    let r := check q l
    ⟨state s a.offer == a.said && r.valid,r.finish,
      (a.said != .silent).toNat + r.relay,(off q).toNat + r.detector⟩

def join (g : List ι) (said : ι → Offer) : Pair :=
  ⟨g.any (fun i => said i == .left),g.any (fun i => said i == .right)⟩

def localRun (p : States ι) (w : List (Cue ι)) (i : ι) :=
  check (p i) (w.map (part i))

def receipt (p : States ι) (w : List (Cue ι)) : Report ι :=
  ⟨fun i => hold (localRun p w i).finish,w.map Cue.heard,
   fun i => (localRun p w i).relay,fun i => (localRun p w i).detector⟩

def Agrees (g : List ι) (p : States ι) (w : List (Cue ι)) :=
  (∀ a ∈ w, join g a.said = a.heard) ∧ ∀ i, (localRun p w i).valid = true

variable {w : List (Cue ι)} {a : Cue ι} {s : Pool ι}

theorem agrees_cons :
    Agrees g p (a::w) ↔
      a.said = offers a.action p ∧ a.heard = vote g a.action p ∧
      Agrees g (next g a.action p) w := by
  simp only [Agrees,List.forall_mem_cons,localRun,List.map_cons,part,check,Bool.and_eq_true,
    beq_iff_eq,forall_and]
  constructor
  · rintro ⟨⟨m,h⟩,e,u⟩
    have d : offers a.action p = a.said := funext e
    rw [←d] at m
    have r : vote g a.action p = a.heard := m
    rw [←r] at u
    exact ⟨d.symm,r.symm,h,u⟩
  rintro ⟨d,v,h,u⟩
  rw [d,v]
  exact ⟨⟨rfl,h⟩,fun _ => rfl,u⟩

theorem Agrees.result (h : Agrees g p w) :
    report (play g p (w.map Cue.action)) = receipt p w := by
  induction w generalizing p
  · rfl
  rename_i a w ih
  obtain ⟨d,v,h⟩ := agrees_cons.mp h
  rw [List.map_cons,report_cons,ih h]
  simp only [receipt,localRun,List.map_cons,firstReport,check,part,project_send,project_hold,d,v]
  rfl

theorem Agrees.realizes (h : Agrees g (encode s) w) (ok : Checked (w.map Cue.action)) :
    Realizes g s (w.map Cue.action) (receipt (encode s) w) := by
  rw [←h.result]
  exact certified ok

def actual (g : List ι) (p : States ι) : List (Action ι) → List (Cue ι)
  | [] => []
  | u::l => ⟨u,vote g u p,offers u p⟩ :: actual g (next g u p) l

theorem actual_valid (l : List (Action ι)) :
    (actual g p l).map Cue.action = l ∧ Agrees g p (actual g p l) := by
  induction l generalizing p
  · exact ⟨rfl,by simp [actual,Agrees,localRun,check]⟩
  rename_i u l ih
  obtain ⟨e,h⟩ := ih (p:=next g u p)
  simp [actual,e,agrees_cons,h]

theorem Agrees.unique (h : Agrees g p w) : actual g p (w.map Cue.action) = w := by
  induction w generalizing p
  · rfl
  rename_i a w ih
  obtain ⟨d,v,h⟩ := agrees_cons.mp h
  rw [List.map_cons,actual,ih h,←d,←v]

def mix (x y : Pair) : Pair :=
  ⟨x.left || y.left,x.right || y.right⟩

theorem join_append (g h : List ι) (said : ι → Offer) :
    join (g ++ h) said = mix (join g said) (join h said) := by
  simp [join,mix]

theorem parallel (h : List ι) :
    Agrees (g ++ h) p w ↔
      (∀ a ∈ w, mix (join g a.said) (join h a.said) = a.heard) ∧
      ∀ i, (localRun p w i).valid = true := by
  simp only [Agrees,join_append]

end Pinwheel.Collective.Flow.Chorus
