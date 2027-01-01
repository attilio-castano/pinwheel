import Pinwheel.Collective.FlowMove

/-! Insert a non-destructive question at an internal boundary.
A future computation can proceed while the meter retains this answer. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι : Type} {g : List ι} {s y z : Pool ι} {m : Report ι}
  {w u : List (Action ι)} {q : ι → Bool} {t : Nat}

def markAt (w : List (Action ι)) (q : ι → Bool) (u : List (Action ι)) :=
  w ++ probe q :: u

theorem after_mark (xs : List Pair) {j : Nat} (h : j < t) :
    total (finalMask j) t xs = xs.length := by
  induction xs generalizing t
  · rfl
  rename_i x xs ih
  rw [total,ih (by omega),show finalMask j t = empty from if_neg (by omega)]
  simp [meets,empty,Nat.add_comm]

theorem sample_inside (xs ys : List Pair) (v : Pair) (t : Nat) :
    total (finalMask (t+12*xs.length)) t (xs ++ v::ys) =
    xs.length + ys.length + v.left.toNat := by
  induction xs generalizing t
  · simp [total,finalMask,meets,after_mark _ (show t < t+12 by omega),Nat.add_comm]
  rename_i x xs ih
  rw [List.cons_append,total,List.length_cons]
  have e : t+12*(xs.length+1) = t+12+12*xs.length := by omega
  have k : finalMask (t+12*(xs.length+1)) t = empty := if_neg (by omega)
  rw [k,e,ih]
  simp [meets,empty]
  omega

theorem probe_result :
    Realizes g y [probe q] (run g y [probe q]) ∧ (run g y [probe q]).finish = y := by
  refine ⟨ordered_macro (valid_cons.mpr ⟨.inl rfl,by simp [Valid]⟩),?_⟩
  funext i
  simp [run,probe,change,effect]

theorem Moves.mark (a : Moves g s w y) (b : Moves g y u z) (q : ι → Bool) (t : Nat) :
    ∃ m, Realizes g s (markAt w q u) m ∧ m.finish = z ∧
      total (finalMask (t+12*w.length)) t m.words =
        w.length + u.length + (any g y q).toNat := by
  obtain ⟨r,c,rfl⟩ := a
  obtain ⟨m,d,rfl⟩ := b
  obtain ⟨p,e⟩ := probe_result (g:=g) (y:=r.finish) (q:=q)
  have j := p.thenDo (show Realizes g (run g r.finish [probe q]).finish u m by rwa [e])
  refine ⟨_,c.thenDo j,rfl,?_⟩
  simp only [append,run,List.cons_append,List.nil_append]
  rw [←c.size,sample_inside,probe,early_vote,d.size]

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (Board)
open Cadence (Sample)

variable {a c : Nat} {b : Board a ι}
  {p : Program} {h : Execution a p} {p' : Program} {rx : Execution c p'}

structure Marked (b : Board a ι) (h : Execution a p) (rx : Execution c p')
    (g : List ι) (t : Nat) (w : List (Action ι)) (q : ι → Bool) (u : List (Action ι)) : Prop where
  connected : Given b g t (markAt w q u)
  clear : Clear b g (stop t (markAt w q u).length) (markAt w q u).length
  still : Still b g (stop t (markAt w q u).length) (markAt w q u).length
  meter : CounterAt b g h (finalMask (t+12*w.length)) t (markAt w q u)
  policy : Policy h rx t (markAt w q u).length (fun k => k = w.length+u.length+1)

theorem Moves.sample {v : Bool} (k : Moves g (forget initial) w y) (l : Moves g y u z)
    (e : any g y q = v) (r : Marked b h rx g t w q u) :
    Moves g (forget initial) (markAt w q u) z ∧
    Sample rx (t+1) (stamp t (w.length+u.length+1) (w.length+u.length+v.toNat)) (v = true) := by
  obtain ⟨m,runs,fin,cost⟩ := k.mark l q t
  refine ⟨⟨m,runs,fin⟩,?_⟩
  have d := (runs.physical r.connected r.clear r.still r.meter r.policy).2.2
  rw [cost,e] at d
  simpa [markAt,Nat.add_assoc] using d

end Pinwheel.Collective.Flow
