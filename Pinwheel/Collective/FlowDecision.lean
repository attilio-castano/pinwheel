import Pinwheel.Collective.FlowPaths
import Pinwheel.Collective.FlowProbe

/-! No run-time branching in the installation. Two static votes per level
select the requested leaf. Any Boolean labelling can be read. -/
namespace Pinwheel.Collective.Flow.Question

open Duplex

variable {I V S : Type} {g : List I} {x : I → V} {q : Plan I V} {d k r : Nat}
  {h : List Bool} {s : Pool S} {j : S} {a : Bool}
  {b : Book I S} {out : List Bool → Bool}

def program (b : Book I S) (q : Plan I V) (x : I → V) (k : Nat) :
    Nat → List (Action S)
  | 0 => []
  | n+1 => cast (test b q x k) :: cast (reply b k) :: program b q x (k+1) n

def read (b : Book I S) (out : List Bool → Bool) := fun j => out (b.label j)

theorem valid : Valid (program b q x k r) := by
  induction r generalizing k
  · simp [program,Valid]
  rename_i r ih
  rw [program,valid_cons,valid_cons]
  exact ⟨.inl rfl,.inl rfl,ih⟩

theorem length : (program b q x k r).length = 2*r := by
  induction r generalizing k
  · rfl
  rename_i r ih
  rw [program,List.length_cons,List.length_cons,ih,Nat.mul_succ]

theorem run (e : Enough b g q d) (u : h.length+r ≤ d) (f : Alive b h s) :
    Alive b (path g q x h r) (finish b.ports s (program b q x h.length r)) := by
  induction r generalizing h s
  · exact f
  rename_i r ih
  rw [program,path,finish_cons,finish_cons]
  have w := ih (show (h++[ask g q x h]).length + r ≤ d by simp; omega)
    (select e (by omega) f)
  simpa only [List.length_append,List.length_singleton,active] using w

theorem finish_vote (e : Enough b g q d) (u : h.length = d) (f : Alive b h s) :
    any b.ports s (read b out) = out h := by
  apply Bool.eq_iff_iff.mpr
  rw [any_iff]
  constructor
  · rintro ⟨j,m,r,v⟩
    have p := (f j m).mp r
    rw [matchesAt,u,←e.long j m,List.take_length] at p
    rwa [read,p] at v
  intro v
  obtain ⟨j,m,p⟩ := e.cover h u
  exact ⟨j,m,(f j m).mpr (by simp [matchesAt,p]),by simp [read,p,v]⟩

theorem resolves (e : Enough b g q d) :
    residual b.ports (program b q x 0 d) (read b out) = out (path g q x [] d) := by
  unfold residual
  apply finish_vote e (by rw [depth]; simp)
  exact run (h:=[]) e (by simp) (fun _ _ => by simp [matchesAt,forget,initial,hold])

def script (b : Book I S) (q : Plan I V) (k : Nat) : Nat → List (Local S V)
  | 0 => []
  | n+1 =>
    ⟨fun j v => if q ((b.label j).take k) (b.owner j) v then .left else .silent,
      full,fun j _ => ⟨!bitAt b k j,false⟩⟩ ::
    ⟨fun j _ => if !(bitAt b k j) then .left else .silent,
      full,fun j _ => ⟨bitAt b k j,false⟩⟩ ::
    script b q (k+1) n

theorem private_inputs :
    schedule (x ∘ b.owner) (script b q k r) = program b q x k r := by
  induction r generalizing k
  · rfl
  rename_i n ih
  simp only [schedule,script,List.map_cons,program]
  unfold schedule at ih
  rw [ih]
  rfl

open Program.StreamingReady Pipeline Cycle Sink
open Inhibit (Board)
open Cadence (Sample)

variable {m n t : Nat} {hwd : Board m S}
  {u : Program} {meter : Execution m u} {v : Program} {rx : Execution n v}

theorem device (e : Enough b g q d)
    (wire : Readout hwd meter rx b.ports t (program b q x 0 d) (read b out)) :
    let y := out (path g q x [] d)
    Sample rx (t+1) (stamp t (2*d+1) (2*d+y.toNat)) (y = true) := by
  have p := readout valid (resolves e) wire
  rwa [length] at p

end Pinwheel.Collective.Flow.Question
