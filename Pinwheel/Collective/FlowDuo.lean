import Pinwheel.Collective.FlowTrioExact

/-! Two possible renewal patterns. For one encoding every site chooses
one time to offer and one time to listen. An alternative permits a
double listener and will use just two of the three local choices. -/
namespace Pinwheel.Collective.Flow.Duo

open Duplex Screen

variable {ι ρ : Type} {g : List ι} {x y d : Mask ι} {b : Bool}

inductive Choice where
  | early
  | cross
  | same

inductive Cmd (ι : Type) where
  | A (mask : Mask ι)
  | vote (v : ι → Choice)

open Cmd

def sent : Choice → Offer
  | .early => .left
  | _ => .right

def listen (both : Bool) : Choice → Pair
  | .early => ⟨false,true⟩
  | .cross => ⟨true,false⟩
  | .same => ⟨both,true⟩

def emit (both : Bool) : Cmd ι → Action ι
  | .A m => ⟨fun _ => .left,fun i => ⟨m i,!m i⟩,wipe⟩
  | .vote v => ⟨sent ∘ v,listen both ∘ v,flush⟩

def tape (b : Bool) (w : List (Cmd ι)) := w.map (emit b)

def rename (f : ι → ρ) : Cmd ρ → Cmd ι
  | .A a => .A (a ∘ f)
  | .vote v => .vote (v ∘ f)

def run (g : List ι) (s : Pool ι) (b : Bool) (w : List (Cmd ι)) := finish g s (tape b w)

variable {w : List (Cmd ι)} {v : List (Cmd ρ)} {f : ι → ρ} {s : Pool ι}

theorem valid : Valid (tape b w) := by
  intro a m
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
  cases q
  · exact .inr (fun _ => by simp [emit])
  exact .inl rfl

theorem cost : (tape b w).length = w.length := by
  simp [tape]

theorem single {u : Cmd ι} {i : ι} :
    (emit false u).offer i ≠ .silent ∧ ((emit false u).drop i).left ≠ ((emit false u).drop i).right := by
  cases u
  · rename_i a
    simp [emit]
  rename_i v
  cases e : v i <;> simp [emit,sent,listen,e]

theorem choices {u : Cmd ι} : (emit b u).keep = flush ∨ (emit b u).keep = wipe := by
  cases u <;> simp [emit]

theorem renamed : tape b (v.map (rename f)) = (tape b v).map (Copy.action f) := by
  simp only [tape,List.map_map]
  apply List.map_congr_left
  intro u _
  cases u <;> rfl

theorem append {p : List (Cmd ι)} : run g s b (p++w) = run g (run g s b p) b w := by
  simp only [run,tape,List.map_append,finish_append]

theorem entered : (forget initial : Pool ι) = enroll everybody := by
  rfl

theorem early_step {d : Mask ι} :
    step g (emit b (.A d)) s = step g (Trio.op (.A d)).emit s := by
  have e : (answers g (emit b (.A d)) s).right = false := by simp [answers,send,emit]; grind
  funext j
  rw [step,step]
  rw [show answers g (Trio.op (.A d)).emit s = answers g (emit b (.A d)) s by rfl]
  generalize answers g _ _ = p at *
  cases s j <;> simp [Trio.op,Core.A,Core.Op.emit,issue,emit,wipe,advance,e,everybody]

theorem actual {y : Pool ι} (a : Moves g s (tape b w) y) : run g s b w = y := by
  obtain ⟨r,h,t⟩ := a
  have p := (ordered_macro (s:=s) (g:=g) (valid (w:=w) (b:=b))) _ decode_encode
  rw [h _ decode_encode] at p
  rw [run,finish,←p,t]

theorem two [DecidableEq (Mask ι)] {v : List (Cmd Bool)} {a t : Mask Bool} {m : Bool}
    (c : Covers g) (h : Role.filled d) (e : Role.checks (tape b v) a t m = true) :
    run g (enroll x) b (v.map (rename d)) = enroll (InPlace.edit x ⟨a ∘ d,t ∘ d,m⟩) := by
  apply actual
  rw [renamed]
  exact Role.complete c h valid e

end Pinwheel.Collective.Flow.Duo
