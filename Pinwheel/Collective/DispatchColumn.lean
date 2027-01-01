import Pinwheel.Collective.DispatchFlag

/-! Compile the bits of each bidder independently. Every winner is attained
whenever a designated supplier participates. -/
namespace Pinwheel.Collective.Dispatch

open Standings (Field label hasZero)
open Opportunity (Role Round bids winner observed message)

variable {ι : Type} {g : List ι} {i j : ι} {a : Field ι} {v : Round ι}
  {x y d : Nat} {w : ι → List Bool}

def columns (d : Nat) (w : ι → List Bool) : List (Field ι) :=
  List.ofFn fun j : Fin d => fun i => (w i)[j.val]?.getD false

def candidate (g : List ι) (a : Field ι) (v : Round ι) (i : ι) :=
  i ∈ g ∧ bids v i = true ∧ a i = true

theorem projection (h : (w i).length = d) :
    (columns d w).map (fun b => b i) = w i := by
  subst d
  rw [columns,List.map_ofFn]
  simp [Function.comp_def]

theorem binary_length (d x : Nat) : (Listen.encode d x).length = d := by
  induction d generalizing x
  · rfl
  rename_i d ih
  rw [Listen.encode]
  split <;> simp [ih]

theorem binary_value (p : x < 2^d) : Radix.value (Listen.encode d x) = x := by
  induction d generalizing x
  · simp at p
    simp [Listen.encode,p,Radix.value]
  rename_i d ih
  rw [Nat.pow_succ] at p
  rw [Listen.encode]
  split
  · simp [Radix.value,binary_length,ih (x:=x-2^d) (by omega)]
    omega
  · simp [Radix.value,binary_length,ih (x:=x) (by omega)]

theorem has_zero (fit : label v.bits i + 1 < 2^v.bits.length) : hasZero v.bits i = true := by
  rw [←Bool.not_eq_false]
  intro h
  have q : ((v.bits.map fun b => b i).any fun x => !x) = false := by
    simpa only [hasZero,List.any_map,Function.comp_def] using h
  have p := Standings.oneValue q
  simp only [List.length_map] at p
  exact Nat.ne_of_lt fit p

theorem contender :
    x ∈ Opportunity.roster g a v ↔ ∃ i, candidate g a v i ∧ label v.bits i = x := by
  rw [Opportunity.roster,Standings.roster_mem (Standings.label_fit _)]
  simp only [candidate,Standings.Member,and_assoc]

theorem best_of (c : candidate g a v i) :
    label v.bits i ≤ winner g a v ∧ ∃ j, candidate g a v j ∧ label v.bits j = winner g a v := by
  have t := Standings.loaded (g:=g) (c:=bids v) (a:=a) (Standings.label_fit v.bits)
  have e : (Opportunity.roster g a v).Pairwise (· > ·) := t.order
  have m := contender.mpr ⟨i,c,rfl⟩
  rw [winner]
  cases l : Opportunity.roster g a v
  · rw [l] at m; contradiction
  rename_i y ys
  rw [l] at m e
  refine ⟨?_,contender.mp (by rw [l]; exact List.mem_cons_self)⟩
  rcases List.mem_cons.mp m with p|p
  · exact Nat.le_of_eq p
  exact Nat.le_of_lt ((List.pairwise_cons.mp e).1 _ p)

theorem first_iff (c : candidate g a v i) :
    label v.bits i = winner g a v ↔
    ∀ j, candidate g a v j → label v.bits j ≤ label v.bits i := by
  constructor
  · exact fun e _ h => Nat.le_trans (best_of h).1 (Nat.le_of_eq e.symm)
  intro h
  obtain ⟨b,j,m,e⟩ := best_of c
  exact Nat.le_antisymm b (e ▸ h j m : winner g a v ≤ _)

theorem active_message (c : candidate g a v i) :
    message g a v = ((observed g a v).map fun b => Duplex.Pair.mk true b) ++ [⟨true,false⟩] := by
  have e := List.ne_nil_of_mem (contender.mpr ⟨i,c,rfl⟩)
  simp [message,e]

theorem actual_bits (e : label v.bits i = winner g a v) :
    observed g a v = v.bits.map (fun b => b i) := by
  unfold observed
  rw [←e,label]
  simpa only [List.length_map] using Listen.decode (bs:=v.bits.map (fun b => b i))

end Pinwheel.Collective.Dispatch
