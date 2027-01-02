import Pinwheel.Collective.FlowPeriodicTable

/-! A recorded bit inside a longer computation. The late vote of the
test slot is exactly the branch taken, in active-low form.
Any continuation can still use the full post-instruction state. -/
namespace Pinwheel.Collective.Flow.Periodic

open Duplex Screen Binary

variable {ι : Type} {g : List ι} {i j : ι} {x y m : Mask ι} {b : Bool}
  [DecidableEq ι] {l : List ι}
  {s : State ι} {a d : Write ι} {u : Instr ι} {us vs : List (Instr ι)}

omit [DecidableEq ι] in
theorem head {p q : Pool ι} {v : Action ι} {w : List (Action ι)} (h : Moves g p (v::w) q) :
    Listen.Gives g p (v::w) q 0 (answers g v p).right := by
  obtain ⟨r,h,y⟩ := h
  refine ⟨r,h,y,answers g v p,?_,rfl⟩
  rw [←h _ decode_encode,report_cons,←project_answers,decode_encode]
  rfl

theorem hear (c : Covers g) :
    Listen.Gives g (save s) (u.lower.map emit) (save (change s u)) 0 (!(change s u).2) := by
  let t : Mask ι := fun i => some i == u.atSite
  suffices e : (!(change s u).2) = (answers g (emit (A t)) (save s)).right by
    rw [e,Instr.lower,List.map_cons]
    exact head (implements c)
  rw [A,public_bits]
  rcases s with ⟨x,b⟩
  cases h : u.atSite
  · simp [save,Binary.ask,t,h,change,select,←Bool.not_eq_true,seen_iff]
  rename_i i
  have e : t = solo i := by funext j; simp [t,h,solo]
  simp [save,Binary.ask,e,solo_seen c,h,change,select,opposite]

theorem mark (c : Covers g) :
    Listen.Gives g (enroll x) ((code everybody (us ++ u :: vs)).map emit)
      (enroll (result x (us ++ u :: vs))) (4+5*us.length)
      (!(change (run (x,true) us) u).2) := by
  have t : Does g (enroll x) (beginWith everybody) (save (x,true)) := by
    have e : Binary.cut x everybody = x := by funext i; simp [Binary.cut,everybody]
    simpa only [e] using launch (y:=x) (m:=everybody) c
  have a := t.thenDo (block (us:=us) c)
  let y := change (run (x,true) us) u
  have d := (block (s:=y) (us:=vs) c).thenDo (close c)
  have p := ((hear (u:=u) (s:=run (x,true) us) c).prefix a).suffix d
  have e : (us.flatMap Instr.lower).length = 5*us.length := by
    simp [Instr.lower,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  have j : (beginWith (ι:=ι) everybody).length = 4 := rfl
  simpa only [result,code,List.flatMap_append,List.flatMap_cons,List.map_append,List.append_assoc,
    List.length_map,List.length_append,j,e,Nat.add_zero,y,seq,show run (run (x,true) us) (u::vs) = run y vs by rfl] using p

def observe (j : ι) (l : List ι) := code everybody (branch j l {} {})

theorem test_vote (c : Covers g) :
    Listen.Gives g (enroll x) ((observe j l).map emit)
      (enroll x) (4+10*l.length) (!(j::l).any x) := by
  have p := mark (x:=x) (us:=testRest j l) (u:=probe j) (vs:=[]) c
  have a : run (x,true) (branch j l {} {}) = (x,(j::l).any x) := by simp [guard,decideWrite,retain]
  have e : (testRest j l).length = 2*l.length := by
    simp [testRest,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  have h : change (run (x,true) (testRest j l)) (probe j) = (x,(j::l).any x) := by
    rw [branch,seq] at a; exact a
  rw [h,e,←Nat.mul_assoc] at p
  have k : result x (testRest j l ++ [probe j]) = x := congrArg Prod.fst a
  rw [k] at p
  exact p

theorem test_size : (observe j l).length = 10*(j::l).length := by
  rw [observe,duration,length,List.length_cons]
  omega

end Pinwheel.Collective.Flow.Periodic
