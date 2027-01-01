import Pinwheel.Collective.CheckpointMark

/-! The charge plus a surviving vote gives the first rejection position, independent of all later rows. -/
namespace Pinwheel.Collective.Checkpoint

variable {v : Test} {vs : List Test} {bs cs : List Bool} {a b : Bool}
  {ns : List Nat} {ts : List (List Test)} {d n : Nat}

def checks (d : Nat) : List (List Test) → List Nat → List Bool
  | [],_ => []
  | vs::ts,xs => (row vs (Listen.encode d (xs.headD 0))).pass :: checks d ts xs.tail

def number (bs : List Bool) := (bs.takeWhile id).length + 1

def due (s : Result) (n : Nat) := s.paid + if s.pass then n else 0

def bill (d : Nat) (b : Bool) (ts : List (List Test)) (ns : List Nat) :=
  due (evaluate d (ts.map (init b)) ns) 1

theorem numberCons : number (a::bs) = if a then number bs+1 else 1 := by
  cases a <;> simp [number]

theorem index (h : ∀ vs ∈ ts, vs ≠ []) :
    bill d true ts ns = number (checks d ts ns) := by
  induction ts generalizing ns
  · rfl
  rename_i vs ts ih
  have t : vs.isEmpty = false := by simpa using h vs List.mem_cons_self
  have e := ih (fun v p => h v (List.mem_cons_of_mem _ p)) (ns:=ns.tail)
  unfold bill due at e ⊢
  rw [List.map_cons,evaluate,marked,checks,numberCons]
  cases p : (row vs (Listen.encode d (ns.headD 0))).pass <;>
    simp only [link,t,Bool.false_eq_true,if_false,Bool.toNat_true,p,if_true,Nat.add_zero]
  omega

theorem silent : bill d false ts ns = ((checks d ts ns).all id).toNat := by
  induction ts generalizing ns
  · rfl
  rename_i vs ts ih
  have e := ih (ns:=ns.tail)
  unfold bill due at e ⊢
  rw [List.map_cons,evaluate,marked,checks]
  cases p : (row vs (Listen.encode d (ns.headD 0))).pass <;> simp only [link,p,if_true,
    Bool.false_eq_true,if_false,Bool.toNat_false,ite_self,Nat.zero_add,List.all_cons,id_eq,
    Bool.false_and,Bool.true_and,e]

end Pinwheel.Collective.Checkpoint
