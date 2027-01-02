import Pinwheel.Collective.BanksStep

/-! Compose simultaneous waves. A quiet strobe in just one bank also occupies a full slot. -/
namespace Pinwheel.Collective.Banks

open Inhibit Cycle Sink

variable {κ ι : Type} {a t n j : Nat} {g : Group ι} {wire : κ → κ}
  {b : κ → Board a ι} {s : κ → States ι} {u : κ → Command ι} {k : κ} {i : ι}
  {r d : κ → Counter ι} {w v : List (κ → Command ι)}

structure Trace (κ ι : Type) where
  finish : Config κ ι
  bits : κ → List Bool
  rays : Bill κ ι
  holds : Bill κ ι

def zero : Bill κ ι := fun _ _ => 0

def compute (wire : κ → κ) (g : Group ι) (s : Config κ ι) : List (Wave κ ι) → Trace κ ι
  | [] => ⟨s,fun _ => [],zero,zero⟩
  | u::w =>
    let after := advance wire g u s
    let rest := compute wire g after w
    ⟨rest.finish,fun k => yes g (u k) (s k)::rest.bits k,
      fun k => creditR (u k) (s k) (rest.rays k),debit after rest.holds⟩

def net (b : Ports a κ ι) (wire : κ → κ) (g : Group ι) (t : Nat) : List (Wave κ ι) → Prop
  | [] => True
  | u::w => LinkedAt b wire g t u ∧ net b wire g (t+12) w

def signals (b : Ports a κ ι) (wire : κ → κ) (g : Group ι) (s : Config κ ι)
    (t : Nat) : List (Wave κ ι) → Prop
  | [] => True
  | u::w => Public b g t u s ∧ signals b wire g (advance wire g u s) (t+12) w

def add (r d : Bill κ ι) : Bill κ ι := fun k i => r k i+d k i

def join (p q : Trace κ ι) : Trace κ ι :=
  ⟨q.finish,fun k => p.bits k ++ q.bits k,add p.rays q.rays,add p.holds q.holds⟩

theorem paste (wire : κ → κ) (g : Group ι) (s : Config κ ι) (w v : List (Wave κ ι)) :
    compute wire g s (w++v) =
      join (compute wire g s w) (compute wire g (compute wire g s w).finish v) := by
  induction w generalizing s
  · simp [join,compute]
    unfold add zero
    simp
  · rename_i u w ih
    simp [compute,ih,join,funext_iff,add,creditR,debit,Nat.add_assoc]

theorem read (z : signals b wire g s t w) (k : κ) :
    observed (b k) g t w.length = (compute wire g s w).bits k := by
  induction w generalizing s t
  · rfl
  · rename_i u w ih
    obtain ⟨a,tail⟩ := z
    simp [observed,a.answer,ih tail,compute]

theorem run (z : net b wire g t w)
    (warm : Aligned b g t s (add (compute wire g s w).rays r) (add (compute wire g s w).holds d))
    (fr : funded g r) (fd : funded g d) :
    Aligned b g (t+12*w.length) (compute wire g s w).finish r d ∧ signals b wire g s t w := by
  induction w generalizing s t
  · unfold add at warm
    simpa [compute,zero,signals] using warm
  rename_i u w ih
  obtain ⟨a,tail⟩ := z
  let after := advance wire g u s
  let x := compute wire g after w
  have e : Aligned b g t s (fun k => creditR (u k) (s k) (add x.rays r k))
      (debit after (add x.holds d)) := by
    simp only [compute] at warm
    unfold add creditR debit at warm ⊢
    simpa [x,after,Nat.add_assoc] using warm
  obtain ⟨go,first⟩ := tick a e (fun k i h => Nat.add_pos_right _ (fr k i h))
    (fun k i h => Nat.add_pos_right _ (fd k i h))
  obtain ⟨endAt,seen⟩ := ih tail go
  refine ⟨?_,first,seen⟩
  simpa [Nat.mul_succ,compute,Nat.add_assoc,Nat.add_comm 12] using endAt

end Pinwheel.Collective.Banks
