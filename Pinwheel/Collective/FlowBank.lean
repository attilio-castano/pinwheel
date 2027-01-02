import Pinwheel.Collective.FlowControl
import Pinwheel.Collective.FlowMove

/-! One programming interface for positive OR and negative NAND layouts.
An arbitrary finite chain feeds back internally. Only a final probe is read. -/
namespace Pinwheel.Collective.Flow.Logic

open Duplex Chorus

variable {α : Type}

structure Update (α : Type) where
  short : Bool
  table : α → Table
  source : α → Bool

def allowed (d : Bool) (u : Update α) :=
  (d || u.short) = true ∧ ∀ i, legal u.short (u.table i) = true

def trigger (zeros : Bool) (l : List α) (x : α → Bool) (u : Update α) :=
  l.any fun i => x i != zeros && u.source i

def assign (zeros : Bool) (l : List α) (x : α → Bool) (u : Update α) :=
  fun i => eval (u.table i) (x i) (trigger zeros l x u)

structure Layout (α β : Type) where
  zeros : Bool
  cells : List α → List β
  pack : (α → Bool) → (β → Bool)
  code : Bool → Update α → List (Action (Port β))
  place : α → β

variable {β : Type} {l : List α} {d : Bool} {u : Update α} {x : α → Bool}
  {b : Layout α β} {us : List (Update α)} {i : α}

def Layout.ports (b : Layout α β) (l : List α) (d : Bool) :=
  group (b.cells l) d

def Layout.pool (b : Layout α β) (x : α → Bool) := box (b.pack x)

def Layout.load (b : Layout α β) (x : α → Bool) : Action (Port β) :=
  seed fun
    | .bit j => b.pack x j
    | .pilot _ => true

def Layout.run (b : Layout α β) (l : List α) (x : α → Bool) (us : List (Update α)) :=
  us.foldl (assign b.zeros l) x

def Layout.compile (b : Layout α β) (d : Bool) (x : α → Bool) (us : List (Update α)) :=
  b.load x :: us.flatMap (b.code d)

structure Implements (b : Layout α β) : Prop where
  place : ∀ {l i}, i ∈ l → b.place i ∈ b.cells l
  copy : ∀ x i, b.pack x (b.place i) = x i
  block : ∀ {d u}, allowed d u → ∀ l x,
    Moves (b.ports l d) (b.pool x) (b.code d u) (b.pool (assign b.zeros l x u))
  time : ∀ {d u}, allowed d u →
    (b.code d u).length = (if u.short then 8 else 14) + (!b.zeros).toNat

theorem execute {r : Rule α} {c : Bool} (h : sound d r) (e : Echoes l r x c) :
    Moves (group l d) (box x) (action d r) (box (change r x c)) := by
  exact ⟨_,closed h e,(prediction h).2⟩

theorem begin (b : Layout α β) (x : α → Bool) :
    Moves (b.ports l d) (forget initial) [b.load x] (b.pool x) := by
  have h : b.ports l d ≠ [] := by cases d <;> simp [Layout.ports,group,pilots]
  rw [Layout.load]
  let init : Port β → Bool := fun j => match j with
    | .bit k => b.pack x k
    | .pilot _ => true
  suffices (fun i => bitState (init i)) = b.pool x from this ▸ seeded init h
  funext j
  cases j <;> rfl

theorem Implements.chain (h : Implements b) (ok : ∀ u ∈ us, allowed d u) :
    Moves (b.ports l d) (forget initial) (b.compile d x us) (b.pool (b.run l x us)) := by
  apply (begin (l:=l) (d:=d) b x).trans (u:=us.flatMap (b.code d))
  exact Moves.fold (step:=assign b.zeros l) (fun r m a => h.block (ok r m) l a)

theorem Implements.length (h : Implements b) (ok : ∀ u ∈ us, allowed d u) :
    (b.compile d x us).length =
      (us.map (fun u => (if u.short then 8 else 14) + (!b.zeros).toNat)).sum + 1 := by
  simp only [Layout.compile,List.length_cons,List.length_flatMap]
  congr 2
  exact List.map_congr_left fun u m => h.time (ok u m)

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (Board)
open Cadence (Sample)

variable [DecidableEq β] {a k t : Nat} {hw : Board a (Port β)}
  {p : Program} {m : Execution a p} {q : Program} {rx : Execution k q}

def query (b : Layout α β) (i : α) := fun j => j == Port.bit (b.place i)

theorem Implements.device (h : Implements b) (ok : ∀ u ∈ us, allowed d u)
    (present : i ∈ l)
    (r : Readout hw m rx (b.ports l d) t (b.compile d x us) (query b i)) :
    let n := (b.compile d x us).length
    let v := b.run l x us i
    Sample rx (t+1) (stamp t (n+1) (n+v.toNat)) (v = true) := by
  apply (h.chain ok).read _ r
  have z : Port.bit (b.place i) ∈ b.ports l d :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_,h.place present,rfl⟩)
  unfold query
  rw [any_singleton z]
  simp only [Layout.pool,box,h.copy]
  cases b.run l x us i <;> rfl

end Pinwheel.Collective.Flow.Logic
