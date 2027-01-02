import Pinwheel.Collective.FlowRoster
import Pinwheel.Collective.StandingsMeter

/-! Ask for a policy of the number of complete jobs. At the same time each
person gets an individual assignment from their two dates. -/
namespace Pinwheel.Collective.Flow.Crew

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι} {s : Pool ι} {x : Mask ι}
  {j : Job ι} {js vs us : List (Job ι)} {t : Nat}

open Standings (timed pad selectAt)

def failed (g : List ι) (x : Mask ι) : List (Job ι) → Nat
  | [] => 0
  | j::js => (!present g x j.races).toNat + failed g (after g x j) js

def masks : List (Job ι) → List Pair
  | [] => []
  | j::js => List.replicate (before j).length empty ++ ⟨true,false⟩ :: masks js

def watch (t : Nat) (js : List (Job ι)) := selectAt t (empty :: masks js)

variable {mask : Nat → Pair}

theorem tally (z : Covers g) (e : fits js) (h : timed mask t (masks js)) :
    total mask t (run g (enroll x) (jobs js)).words + failed g x js = (jobs js).length := by
  induction js generalizing x t
  · rfl
  rename_i j js ih
  have p := e _ List.mem_cons_self
  let u := answers g (award (entrants j.races)) (finish g (enroll x) (before j))
  have a : (run g (enroll x) (round j)).words = (run g (enroll x) (before j)).words ++ [u] := by
    rw [split_round,compose]
    rfl
  rw [masks,←size g (enroll x)] at h
  obtain ⟨clock,q⟩ := pad (ns:=u :: (run g (enroll (after g x j)) (jobs js)).words) h
  rw [size,timed] at clock
  rw [size] at q
  have b := ih (x:=after g x j) (fun _ m => e _ (List.mem_cons_of_mem _ m)) clock.2
  rw [jobs,List.flatMap_cons,←jobs,compose]
  simp only [Flow.append,a,List.append_assoc,List.singleton_append]
  rw [←finish,transition z p]
  rw [q,total,clock.1,failed,List.length_append,split_round,List.length_append,List.length_singleton]
  have r : u.left = present g x j.races := announces z p
  cases v : present g x j.races <;> simp [meets,r,v] <;> omega

theorem address (z : Covers g) (e : fits js) :
    total (watch t js) t (run g (forget initial) (tape x js)).words = (tape x js).length - failed g x js := by
  have c : timed (watch t js) t (empty :: masks js) := by
    apply Standings.clocked
    intro i
    simp [watch,selectAt]
  obtain ⟨b,d⟩ := c
  have a := tally (x:=x) z e d
  rw [tape,run]
  dsimp only
  rw [total,b,entered z,List.length_cons]
  simp [meets,empty]
  omega

open Program.StreamingReady Pipeline

variable {a b : Nat} {board : Inhibit.Board a ι}
  {p v : Program} {h : Execution a p} {rx : Execution b v} {policy : Skew.Line}

theorem device (c : Covers g) (e : fits js)
    (z : Given board g t (tape x js))
    (clear : Duplex.Clear board g (stop t (tape x js).length) (tape x js).length)
    (still : Still board g (stop t (tape x js).length) (tape x js).length)
    (conf : CounterAt board g h (watch t js) t (tape x js))
    (q : Policy h rx t (tape x js).length policy) :
    let n := (tape x js).length
    let k := n - failed g x js
    Cadence.Sample rx (t+1) (stamp t n k) (policy k) ∧
    ∀ i ∈ g, Opportunity.ResultAt board t n i (ticket g x js i) := by
  obtain ⟨_,m,k⟩ := Fee.device (ordered_macro ordered_tape) z clear still conf q
  rw [address c e] at m
  exact ⟨m,fun i p => (receipts (x:=x) (i:=i) c e) ▸ k i p⟩

end Pinwheel.Collective.Flow.Crew
