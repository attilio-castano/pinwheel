import Pinwheel.Collective.FlowTwoRoles

/-! Three instructions. An early or late vote of all ready sites with
expiry on silence, or protection by one set at the later time. -/
namespace Pinwheel.Collective.Flow.Trio

open Duplex Screen

inductive Cmd (ι : Type) where
  | A (mask : Mask ι)
  | B (mask : Mask ι)
  | P (mask : Mask ι)

open Cmd

def op : Cmd ι → Core.Op ι
  | A a => Core.A false everybody a
  | B a => Core.B false everybody a
  | P a => Core.B true a (opposite a)

def tape (w : List (Cmd ι)) := (w.map op).map Core.Op.emit
def run (g : List ι) (pool : Pool ι) (w : List (Cmd ι)) := finish g pool (tape w)

def rename (f : ι → ρ) : Cmd ρ → Cmd ι
  | A a => A (a ∘ f)
  | B a => B (a ∘ f)
  | P a => P (a ∘ f)

variable {ι ρ : Type} {g : List ι} {x y d : Mask ι} {w : List (Cmd ι)}

theorem valid : Valid (tape w) := by
  exact Core.valid

theorem cost : (tape w).length = w.length := by
  simp [tape]

theorem join {u : List (Cmd ι)} : run g (enroll x) (u++w) = run g (run g (enroll x) u) w := by
  simp only [run,tape,List.map_append,finish_append]

theorem renamed {f : ι → ρ} {v : List (Cmd ρ)} :
    tape (v.map (rename f)) = (tape v).map (Copy.action f) := by
  simp only [tape,List.map_map]
  apply List.map_congr_left
  intro s _
  cases s <;> rfl

theorem realize [DecidableEq (Mask ι)] {v : List (Cmd Bool)} {a b : Mask Bool} {m : Bool}
    (c : Covers g) (h : Role.filled d) (e : Role.checks (tape v) a b m = true) :
    run g (enroll x) (v.map (rename d)) = enroll (InPlace.edit x ⟨a ∘ d,b ∘ d,m⟩) := by
  obtain ⟨r,u,t⟩ := Role.complete (x:=x) c h valid e
  have p := (ordered_macro (g:=g) (s:=enroll x) (Role.valid (f:=d) (valid (w:=v)))) _ decode_encode
  rw [u _ decode_encode] at p
  rw [run,renamed,finish,←p,t]

def stem : List (Cmd Bool) :=
  [P id,A nobody,P not,B not,B id,P id,B id,B everybody]

def proper := stem ++ [A id,A not,B nobody,P not,B not,A nobody,P not,A everybody,B nobody]
def full := stem ++ [A everybody,B nobody,A everybody,B nobody]
def put := stem ++ [P not,A nobody,A everybody,B nobody]

end Pinwheel.Collective.Flow.Trio
