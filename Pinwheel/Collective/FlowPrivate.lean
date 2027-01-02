import Pinwheel.Collective.FlowChain
import Pinwheel.Collective.FlowPacket

/-! Factor a split upload by physical owner. Each TX string depends on
its row or the public program and can be emitted before the first vote. -/
namespace Pinwheel.Collective.Flow.Private

open Duplex
open Admit (Graph Request)
open Repair

variable {ι : Type} {i : ι} {w v : List (Action ι)} {k n : Nat}
  {a a' : Request} {b b' e e' : Graph} {j : Repair.Site n}

def row (i : ι) (w : List (Action ι)) := w.map (fun u => (u.offer i,u.drop i))

def localBit (z : Offer × Pair) (j : Nat) :=
  !(if strobe (2*j) then !key z.1 (2*j) else drive z.2 (2*j))

def localTX (l : List (Offer × Pair)) :=
  Packet.stream (l ++ [(.silent,empty)]) localBit (List.replicate (2*l.length+7) true)

def markerTX (l : List Pair) :=
  Packet.stream (l ++ [empty]) (fun c j => !marker c (2*j+1)) (List.replicate (2*l.length+6) true)

theorem wire : Packet.site i w = localTX (row i w) := by
  simp only [Packet.site,localTX,row,Packet.stream,close,List.flatMap_append,List.flatMap_map,
    List.length_map]
  rfl

theorem timing : Packet.renewal w = markerTX (w.map Action.keep) := by
  simp only [Packet.renewal,markerTX,Packet.stream,close,List.flatMap_append,List.flatMap_map,
    List.length_map]
  rfl

theorem sequence : row i (w ++ v) = row i w ++ row i v := by
  exact List.map_append

theorem put {d : Nat → ι → Pair} :
    (Place.put d k w).map Action.keep = w.map Action.keep := by
  induction w generalizing k
  · rfl
  rename_i u w ih
  simp only [Place.put,List.map_cons,ih]

theorem same_row {d : Nat → ι → Pair} {l m : List (ι → Offer)}
    (h : l.map (fun u => u i) = m.map (fun u => u i)) :
    row i (Place.put d k (Place.raw l)) = row i (Place.put d k (Place.raw m)) := by
  induction l generalizing k m
  · cases m <;> simp_all [Place.raw,Place.put,row]
  rename_i u l ih
  cases m
  · simp at h
  rename_i v m
  simp at h
  simp only [row,Place.raw,Place.put,List.map_cons,h.1]
  exact congrArg _ (ih (k:=k+1) h.2)

theorem frame {l : List (ι → Offer)} (h : l.length = n+1) :
    (Place.raw l).map Action.keep = List.replicate n full ++ [Horizon.retain false] := by
  induction n generalizing l
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h; rfl
  rename_i n ih
  cases l
  · simp at h
  rename_i x l
  simp at h
  have p : l.isEmpty = false := by cases l <;> simp_all
  rw [Place.raw,List.map_cons,p,ih h,List.replicate_succ]
  rfl

def owns (j : Repair.Site n) (a : Request) (b e : Graph) (a' : Request) (b' e' : Graph) :=
  match j with
  | none => ∀ k, k ≤ n → a k = a' k
  | some i => (∀ k, k ≤ i.val → b i.val k = b' i.val k) ∧
              (∀ k, k < i.val → e i.val k = e' i.val k)

def repairTiming (n : Nat) :=
  List.replicate n full ++ [Horizon.retain false] ++ List.replicate n full

theorem owns.send (p : owns j a b e a' b' e') :
    row j (Repair.log n a b) = row j (Repair.log n a' b') := by
  apply same_row
  simp only [calls,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro k m
  cases j
  · simp [source,show a k = a' k from p k (by simp at m; omega)]
  rename_i i
  by_cases l : k ≤ i.val
  · simp [source,p.1 k l]
  simp [source,l]

theorem owns.vote (p : owns j a b e a' b' e') :
    row j (priority n e n) = row j (priority n e' n) := by
  simp only [row,priority,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro k _
  cases j
  · rfl
  rename_i i
  by_cases l : k < i.val
  · simp [contest,issue,neighbors,Admit.conflict,p.2 k l]
  simp [contest,issue,neighbors,Admit.conflict,l]

theorem owns.repair (p : owns j a b e a' b' e') :
    row j (Repair.code n a b e) = row j (Repair.code n a' b' e') := by
  simp only [Repair.code,sequence,p.send,p.vote]

theorem repair_clock :
    (Repair.code n a b e).map Action.keep = repairTiming n := by
  rw [Repair.code,List.map_append,Repair.log,Place.send,put,frame (n:=n) (by simp [calls])]
  simp [repairTiming,priority,contest,issue,List.map_const',Function.comp_def]

open Colors

variable {f : SetOf n → SetOf n} {bit : Fin n}

def tableTiming (n : Nat) :=
  (Periodic.rhythm (Periodic.limit n+2)).map (fun b => (⟨!b,b⟩ : Pair))

theorem table_markers :
    (Periodic.fixed f ++ Periodic.observe bit []).map Prod.fst =
    Periodic.rhythm (Periodic.limit n+2) := by
  rw [List.map_append,Periodic.fixed_clock.1,Periodic.observe,Periodic.markers,Periodic.length]
  rw [Periodic.rhythm,Periodic.rhythm,←List.flatten_append,List.replicate_append_replicate]
  rfl

theorem table_clock :
    (Route.script id (Chain.stage f bit)).map Action.keep = tableTiming n := by
  rw [tableTiming,←table_markers (f:=f) (bit:=bit)]
  simp only [Route.script,Chain.stage,List.map_map]
  rfl

theorem global_tx :
    Packet.renewal (Chain.program a b e f bit) = markerTX (repairTiming n ++ tableTiming n) := by
  rw [timing,Chain.program,List.map_append,repair_clock,table_clock]

theorem owns.local_tx (p : owns j a b e a' b' e') :
    Packet.site j (Chain.program a b e f bit) = Packet.site j (Chain.program a' b' e' f bit) := by
  simp only [wire,Chain.program,sequence,p.repair]

def controls (j : Repair.Site n) (a : Request) (b e : Graph) :=
  match j with
  | none => (a,(fun _ => false : Request),(fun _ => false : Request))
  | some i => ((fun _ => false : Request),b i.val,e i.val)

def upload (j : Repair.Site n) (f : SetOf n → SetOf n) (bit : Fin n)
    (u : Request × Request × Request) :=
  Packet.site j (Chain.program u.1 (fun _ => u.2.1) (fun _ => u.2.2) f bit)

theorem separated :
    Packet.site j (Chain.program a b e f bit) = upload j f bit (controls j a b e) := by
  apply owns.local_tx
  cases j <;> simp [owns,controls]

def shared (w : List (Action ι)) (k : Nat) :=
  (Packet.enable w.length,Packet.renewal w,
   Packet.meter w.length (fun t => if t = k then ⟨false,true⟩ else empty),
   Packet.policy w.length true)

def publicTX (n : Nat) :=
  (Packet.enable (Chain.duration n),markerTX (repairTiming n ++ tableTiming n),
   Packet.meter (Chain.duration n) (fun t => if t = Chain.atSlot n then ⟨false,true⟩ else empty),
   Packet.policy (Chain.duration n) true)

theorem fixed : shared (Chain.program a b e f bit) (Chain.atSlot n) = publicTX n := by
  rw [shared,global_tx,Chain.size]
  rfl

end Pinwheel.Collective.Flow.Private
