import Pinwheel.Collective.PairsTaps

/-! Make the accounting independent of wires and group names.
Assign each pair to exactly one phase in which it fires. -/
namespace Pinwheel.Collective.Pairs

open Concept Crossing Classical

variable {G : Type} {d h j : Nat}
variable {r : Nat → Context (Node d) G} {w t : Nat}

structure Parts (d h : Nat) where
  size : Fin h → Nat
  item : (j : Fin h) → Fin (size j) → Fin d
  inj : ∀ j ⦃x y⦄, item j x = item j y → x = y
  apart : ∀ j k x y, item j x = item k y → j = k
  all : ∀ i, ∃ j x, item j x = i

def Parts.chosen (p : Parts d h) (r : Nat → Context (Node d) G) :=
  ∀ j : Fin h, ∀ x, Fires (r j.val) (p.item j x)

def Wired (r : Nat → Context (Node d) G) (h w t : Nat) :=
  Few (fun b => ∃ j : Fin h, Active (r j.val) b) w ∧
  Few (fun e : Node d × G => ∃ j : Fin h, r j.val e.1 e.2) t

theorem Parts.total_size (p : Parts d h) : total p.size = d := by
  let mem (j : Fin h) (i : Fin d) := ∃ v, p.item j v = i
  apply Nat.le_antisymm
  · have each (j) : Many (mem j) (p.size j) :=
      distinct (fins _) (p.item j) (fun x => ⟨x,rfl⟩) (p.inj j)
    have alone : ∀ j k x, mem j x → mem k x → j = k := by
      rintro j k x ⟨u,rfl⟩ ⟨v,same⟩
      exact p.apart j k _ _ same.symm
    apply capacity (combine mem _ each alone)
    exact cover (fins d) id (fun x _ => ⟨x,rfl⟩)
  have small (j) : Few (mem j) (p.size j) := cover (fins _) (p.item j) (fun _ yes => yes)
  apply capacity _ (collect mem _ small)
  exact distinct (fins d) id p.all (fun _ _ eq => eq)

theorem Solves.parts (ok : Solves r h) : ∃ p : Parts d h, p.chosen r := by
  have schedule (i : Fin d) : ∃ j : Fin h, Fires (r j.val) i := by
    obtain ⟨k,lt,fire⟩ := ok.fires i
    exact ⟨⟨k,lt⟩,fire⟩
  obtain ⟨a,live⟩ := axiomOfChoice schedule
  let xs (j : Fin h) := (List.finRange d).filter (fun i => decide (a i = j))
  have uniq (j : Fin h) : (xs j).Nodup := (List.nodup_finRange d).sublist List.filter_sublist
  have mem (j : Fin h) (i : Fin (xs j).length) : a ((xs j).get i) = j :=
    of_decide_eq_true (List.mem_filter.mp (List.get_mem (xs j) i)).2
  refine ⟨⟨fun j => (xs j).length,fun j => (xs j).get,?_,?_,?_⟩,?_⟩
  · intro j i t same; exact Fin.ext ((List.getElem_inj (uniq j)).mp same)
  · intro j k x y eq; exact (mem j x).symm.trans ((congrArg a eq).trans (mem k y))
  · intro i; exact ⟨a i, List.mem_iff_get.mp (by simp [xs])⟩
  intro j x
  have yes := live ((xs j).get x)
  rw [mem] at yes
  exact yes

theorem Solves.bill (ok : Solves r h) (limit : Wired r h w t) {p : Parts d h} (chosen : p.chosen r)
    (i : Fin h) : d*2+2^p.size i ≤ w ∧ total (fun j => debit (p.size j))+2^p.size i ≤ t := by
  have batch (j) : Batch (r j.val) (p.item j) := ⟨p.inj j,chosen j⟩
  constructor
  · exact capacity (implies ((ok.safe i.isLt).width (batch i)) (fun _ b => ⟨i,b⟩)) limit.1
  let a (j : Fin h) := Used (r j.val) (p.item j)
  have sep : ∀ j k x, a j x → a k x → j = k := by
    rintro j k x ⟨_,u,b,e⟩ ⟨_,v,c,f⟩
    exact p.apart j k u v (congrArg Prod.fst (Option.some.inj (e.symm.trans f)))
  have many := combine a (fun j => debit (p.size j))
    (fun j => (ok.safe j.isLt).taps (batch j)) sep
  have flags := (ok.safe i.isLt).flag (batch i)
  apply capacity _ limit.2
  apply implies (together many flags ?_)
  · rintro x (⟨j,hit⟩|⟨eq,on⟩)
    · exact ⟨j,hit.1⟩
    exact ⟨i,by rw [eq]; exact on⟩
  rintro x ⟨_,_,u,b,e⟩ ⟨eq,_⟩
  rw [eq] at e
  cases e

end Pinwheel.Collective.Pairs
