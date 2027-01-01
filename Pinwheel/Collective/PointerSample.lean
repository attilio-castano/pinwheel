import Pinwheel.Collective.PointerIndex

/-! Both banks can be sampled together. Only the bank sending this hop can answer yes. -/
namespace Pinwheel.Collective.Pointer

open Rounds (fact)

variable {m n k q d b i : Nat}

open Handoff Banks Inhibit

variable {j : Nat} {src : Bool → Bool} {C : Code (Fin q) Nat} {x : Fin q} {fs : List (Table q)}

variable {a t : Nat} {boards : Ports a Bool (Fin q)}

def g (q : Nat) := List.finRange q
def clocks (m : Nat) (fs : List (Table q)) := m*(fs.length+1)
def instant (t m i j : Nat) := t+12*(m*(i+1)+j)+4

theorem extract (p : Board a (Fin q)) (x : Bool)
    (eq : (observed p (g q) t n)[j]? = some x) :
    bus p (g q) (t+12*j+4) = x := by
  induction n generalizing j t
  · simp [observed] at eq
  rename_i n ih
  cases j
  · simpa [observed] using eq
  · rename_i j
    have e := ih (j:=j) (t:=t+12) (by simpa [observed] using eq)
    rw [Nat.mul_succ,show t+(12*j+12)=t+12+12*j by omega]
    exact e

structure Wired (boards : Ports a Bool (Fin q)) (C : Code (Fin q) Nat)
    (t m : Nat) (x : Fin q) (fs : List (Table q)) : Prop where
  sr : ∀ k, ∀ z ∈ g q, Prepared ((boards k).r z) relay t (clocks m fs)
  sd : ∀ k, ∀ z ∈ g q, Prepared ((boards k).d z) detector t (clocks m fs)
  linked : net boards not (g q) t (plan C m x fs ++ [blank])
  close : ∀ k, Clear (boards k) (g q) (t+12*(clocks m fs+1)) (clocks m fs)

theorem Wired.read (h : Wired boards C t m x fs)
    (valid : Distinct C (g q) (List.range m)) (step : i < fs.length) (bit : j < m) (k : Bool) :
    bus (boards k) (g q) (instant t m i j) =
      (bank (flip id) i k && C (reach fs x i) j) := by
  have ne : List.range m ≠ [] := by simp; omega
  have ready : validTables (g q) (rows fs) := fun _ _ _ _ _ => List.mem_finRange _
  have raw := physical (g:=g q) (b:=boards) (src:=id) (wire:=not) (t:=t) (addr:=fun _ => x)
    (fun _ => rfl) (fun _ => List.mem_finRange _) valid ne ready
    (by simpa only [rows,clocks,List.length_map,List.length_range] using h.sr) (by simpa only [rows,clocks,List.length_map,List.length_range] using h.sd) h.linked
    (by simpa only [rows,clocks,List.length_map,List.length_range] using h.close) k
  apply extract (n:=(List.range m).length*((rows fs).length+1)+1)
  rw [raw]
  exact atBit C x step bit k

theorem Wired.ask (h : Wired boards C t m x fs)
    (valid : Distinct C (g q) (List.range m)) (step : i < fs.length) (bit : j < m) :
    (bus (boards false) (g q) (instant t m i j) ||
      bus (boards true) (g q) (instant t m i j)) = C (reach fs x i) j := by
  rw [h.read valid step bit,h.read valid step bit]
  have e : bank (flip id) i true = !bank (flip id) i false :=
    either i (flip id) (alternate (fun _ => rfl)) false
  rw [e]
  cases bank (flip id) i false <;> simp

theorem exampleCost {x : Fin 252} {fs : List (Table 252)} {boards : Ports a Bool (Fin 252)}
    (h : Wired boards code t 10 x fs) (depth : fs.length = 16)
    (step : i < 16) (bit : j < 10) :
    clocks 10 fs = 170 ∧
    (bus (boards false) (g 252) (instant t 10 i j) ||
      bus (boards true) (g 252) (instant t 10 i j)) = code (reach fs x i) j ∧
    ¬ Nonempty (Fixed code positions 16 (4*6115)) := by
  exact ⟨by rw [clocks,depth],h.ask Pointer.legal (by rwa [depth]) bit,impossible⟩

end Pinwheel.Collective.Pointer
