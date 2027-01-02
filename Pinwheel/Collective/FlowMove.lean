import Pinwheel.Collective.FlowProbe
import Pinwheel.Collective.FlowOrder

/-! A specification can hide the intermediate ballots and charges.
They remain available to the physical theorem, even for timed macros. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {s y z : Pool ι} {m : Report ι}
  {w u : List (Action ι)} {q : ι → Bool} {t : Nat}

def Moves (g : List ι) (s : Pool ι) (w : List (Action ι)) (y : Pool ι) :=
  ∃ m, Realizes g s w m ∧ m.finish = y

theorem Moves.trans (h : Moves g s w y) (k : Moves g y u z) : Moves g s (w ++ u) z := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := k
  exact ⟨_,a.thenDo b,rfl⟩

theorem Moves.nil : Moves g s [] s := by
  exact ⟨_,ordered_macro (by simp [Valid]),rfl⟩

theorem ordered_move (h : Valid w) (e : finish g s w = y) : Moves g s w y := by
  exact ⟨_,ordered_macro h,e⟩

theorem Realizes.size (ok : Realizes g s w m) : m.words.length = w.length := by
  rw [←ok _ decode_encode]
  generalize encode s = p
  clear ok
  induction w generalizing p
  · rfl
  rename_i a w ih
  rw [report,play]
  exact congrArg Nat.succ (ih (next g a p))

theorem Moves.fold {α β : Type} {embed : α → Pool ι} {compile : β → List (Action ι)}
    {step : α → β → α} {x : α} {l : List β}
    (h : ∀ r ∈ l, ∀ a, Moves g (embed a) (compile r) (embed (step a r))) :
    Moves g (embed x) (l.flatMap compile) (embed (l.foldl step x)) := by
  induction l generalizing x
  · exact Moves.nil
  rename_i r l ih
  exact (h r List.mem_cons_self x).trans (ih (fun y m => h y (List.mem_cons_of_mem _ m)))

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (Board)
open Cadence (Sample)

variable {a c : Nat} {b : Board a ι}
  {p : Program} {h : Execution a p} {p' : Program} {rx : Execution c p'}

theorem Moves.read {v : Bool} (ok : Moves g (forget initial) w y)
    (e : any g y q = v) (r : Readout b h rx g t w q) :
    Sample rx (t+1) (stamp t (w.length+1) (w.length+v.toNat)) (v = true) := by
  obtain ⟨m,k,rfl⟩ := ok
  have valid : Valid [probe q] := valid_cons.mpr ⟨.inl rfl,by simp [Valid]⟩
  have z := ((k.thenDo (ordered_macro valid)).physical r.connected r.clear r.still r.meter r.policy).2.2
  simp only [append,run,probe,List.length_append,List.length_cons,List.length_nil] at z
  rw [←k.size,sample_last,k.size,early_vote,e] at z
  simpa using z

def seed (x : ι → Bool) : Action ι := issue false false ⟨fun _ => true,fun i => !x i⟩

theorem seeded (x : ι → Bool) (present : g ≠ []) :
    Moves g (forget initial) [seed x] (fun i => bitState (x i)) := by
  apply ordered_move (valid_cons.mpr ⟨.inl rfl,by simp [Valid]⟩)
  have k : any g (forget initial) (fun _ => true) = true := by
    cases g <;> first | contradiction | rfl
  funext i
  rw [finish_cons]
  change step g (seed x) (forget initial) i = _
  rw [seed,change]
  simp only [k]
  cases x i <;> rfl

theorem any_singleton [DecidableEq ι] {i : ι} (m : i ∈ g) :
    any g y (fun j => j == i) = free (y i) := by
  apply Bool.eq_iff_iff.mpr
  simp [any_iff,free,m]

end Pinwheel.Collective.Flow
