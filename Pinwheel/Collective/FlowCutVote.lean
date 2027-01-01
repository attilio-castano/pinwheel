import Pinwheel.Collective.FlowCutOrder
import Pinwheel.Collective.FlowChain

/-! Lower rectangular cuts to early votes with no spare sites. The same
schedule can be routed into the jobs of a live repair calculation. -/
namespace Pinwheel.Collective.Flow.Cut

open Duplex Screen
open Admit (Graph Request)
open Repair (granted)

variable {i j n : Nat} {x y : Request} {e : Graph} {a : Vote Nat} {l : List (Vote Nat)}

def register (n : Nat) (x : Request) := enroll (fun i : Fin n => x i.val)

def act (n : Nat) (a : Vote Nat) : Action (Fin n) :=
  issue false false ⟨a.speakers ∘ Fin.val,a.listeners ∘ Fin.val⟩

def tape (n : Nat) (l : List (Vote Nat)) := l.map (act n)

def Implements (n : Nat) (l : List (Vote Nat)) (e : Graph) :=
  ∀ x, Moves (List.finRange n) (register n x) (tape n l) (register n (granted n e x))

def signal (n : Nat) (x : Request) (a : Vote Nat) :=
  (List.range n).any (fun i => x i && a.speakers i)

theorem heard :
    any (List.finRange n) (register n x) (a.speakers ∘ Fin.val) = signal n x a := by
  apply Bool.eq_iff_iff.mpr
  simp [any_iff,register,enroll,showAt,nobody,signal]
  constructor
  · rintro ⟨i,r,s⟩; exact ⟨i.val,i.isLt,r,s⟩
  rintro ⟨i,b,r,s⟩
  exact ⟨⟨i,b⟩,r,s⟩

theorem contact (h : j < n) :
    fire n (rect a) x j = (x j && !(signal n x a && a.listeners j)) := by
  cases p : a.listeners j <;> simp [rect,fire,signal,h,p]

theorem advance :
    step (List.finRange n) (act n a) (register n x) = register n (fire n (rect a) x) := by
  funext j
  rw [act,change,heard]
  simp only [register,enroll,showAt,nobody,Function.comp_apply,contact j.isLt]
  grind [effect,free,mark]

theorem result :
    finish (List.finRange n) (register n x) (tape n l) = register n (run n (l.map rect) x) := by
  induction l generalizing x
  · rfl
  rename_i a l ih
  rw [tape,List.map_cons,List.map_cons,cons,finish_cons,advance]
  exact ih

theorem legal : Valid (tape n l) := by
  intro a m
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
  exact .inl rfl

theorem moves :
    Moves (List.finRange n) (register n x) (tape n l) (register n (run n (l.map rect) x)) := by
  exact ordered_move legal result

theorem end_unique {ι : Type} {g : List ι} {s y z : Pool ι} {w : List (Action ι)}
    (h : Moves g s w y) (k : Moves g s w z) : y = z := by
  obtain ⟨a,d,rfl⟩ := h
  obtain ⟨b,r,rfl⟩ := k
  rw [←d _ decode_encode,←r _ decode_encode]

theorem register_eq : register n x = register n y ↔ ∀ j, j < n → x j = y j := by
  constructor
  · intro h j b
    have z := congrFun h ⟨j,b⟩
    simp [register,enroll,showAt,nobody] at z
    grind
  intro h
  funext j
  simp [register,enroll,showAt,h _ j.isLt]

theorem exactness : Implements n l e ↔ Solves n (l.map rect) e := by
  constructor
  · exact fun h x => register_eq.mp (end_unique moves (h x))
  intro p x
  rw [←register_eq.mpr (p x)]
  exact moves

theorem family : Rectangles (l.map rect) := by
  intro d h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl⟩

theorem compiled : Implements n l e ↔ Plan n (l.map rect) e := by
  rw [exactness,static family]

theorem check : Implements n l e ↔ Tests n (l.map rect) e := by
  rw [exactness,complete family]

def repair (n : Nat) (r : Request) (b : Graph) (l : List (Vote Nat)) :=
  Repair.log n r b ++ Route.script id (tape n l)

variable {r : Request} {b : Graph}

theorem Implements.moves (p : Implements n l e) :
    Moves (Repair.group n) (forget initial) (repair n r b l)
      (enroll (Repair.jobs n (Repair.awards n r b e))) := by
  have h := Chain.layout.moves (p (Repair.retries n r b))
  rw [register,register,Chain.input,Chain.input] at h
  exact Repair.recorded.trans h

theorem size : (repair n r b l).length = n+1+l.length := by
  rw [repair,List.length_append,Repair.time,Route.size,tape,List.length_map]

open Program.StreamingReady Pipeline

variable {p q t : Nat} {board : Inhibit.Board p (Repair.Site n)} {c d : Program}
  {meter : Execution p c} {rx : Execution q d}

theorem Implements.device (h : Implements n l e) (m : j < n)
    (u : Readout board meter rx (Repair.group n) t (repair n r b l) (Repair.askJob n j)) :
    Cadence.Sample rx (t+1)
      (stamp t (n+1+l.length+1) (n+1+l.length+(Repair.awards n r b e j).toNat))
      (Repair.awards n r b e j = true) := by
  simpa only [size] using h.moves.read (Repair.job_ack m) u

end Pinwheel.Collective.Flow.Cut
