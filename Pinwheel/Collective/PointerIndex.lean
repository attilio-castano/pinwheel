import Pinwheel.Collective.PointerLabels

/-! Select a bit of any prefix by its fixed public column. In each slot only the sending side can answer yes. -/
namespace Pinwheel.Collective.Pointer

open Rounds (fact)

variable {m n k q d b i : Nat}

open Handoff Banks Inhibit

variable {j : Nat} {src : Bool → Bool} {C : Code (Fin q) Nat} {x : Fin q} {fs : List (Table q)}

def rows (fs : List (Table q)) := fs.map (fun f (_ : Bool) => f)

def bank (src : Bool → Bool) : Nat → Bool → Bool
  | 0 => src
  | i+1 => bank (flip src) i

def plan (C : Code (Fin q) Nat) (m : Nat) (x : Fin q) (fs : List (Table q)) :=
  load C (List.range m) id (fun _ => x) (rows fs)

def record (C : Code (Fin q) Nat) (m : Nat) (x : Fin q) (fs : List (Table q)) (k : Bool) :=
  trace C (List.range m) not id (fun _ => x) (rows fs) k ++ [false]

theorem heads (C : Code (Fin q) Nat) (src : Bool → Bool) (x : Fin q)
    (tail : List Bool) (lt : j < m) (k : Bool) :
    (encode C (List.range m) src (fun _ => x) k ++ tail)[j]? =
       some (src k && C x j) := by
  rw [List.getElem?_append_left (by simp [encode,lt])]
  simp [encode,lt]

theorem skip (C : Code (Fin q) Nat) (src : Bool → Bool) (x : Fin q)
    (tail : List Bool) (m i j : Nat) (k : Bool) :
    (encode C (List.range m) src (fun _ => x) k ++ tail)[m*(i+1)+j]? =
      tail[m*i+j]? := by
  rw [List.getElem?_append_right (by simp [encode,Nat.mul_succ]; omega)]
  simp only [encode,List.length_map,List.length_range,Nat.mul_succ]
  rw [show m*i+m+j-m=m*i+j by omega]

theorem prefixAt (C : Code (Fin q) Nat) (src : Bool → Bool) (x : Fin q)
    (step : i < fs.length) (bit : j < m) (k : Bool) :
    (expected C (List.range m) not src (fun _ => x) (rows fs) k ++ [false])[m*i+j]? =
      some (bank src i k && C (reach fs x i) j) := by
  induction fs generalizing i x src
  · simp at step
  rename_i f fs ih
  cases i
  · rw [Nat.mul_zero,Nat.zero_add]
    simp only [rows,List.map_cons,expected,List.append_assoc]
    exact heads C src (f x) _ bit k
  · rename_i i
    simp only [rows,List.map_cons,expected,List.append_assoc]
    exact (skip C src (f x) _ m i j k).trans
      (ih (flip src) (f x) (by simpa using step))

theorem atBit (C : Code (Fin q) Nat) (x : Fin q) (step : i < fs.length) (bit : j < m)
    (k : Bool) :
    (record C m x fs k)[m*(i+1)+j]? =
      some (bank (flip id) i k && C (reach fs x i) j) := by
  unfold record trace
  rw [List.append_assoc,skip]
  exact prefixAt C (flip id) x step bit k

theorem either (i : Nat) (src : Bool → Bool) (h : opposite not src) :
    opposite not (bank src i) := by
  induction i generalizing src
  · exact h
  · rename_i i ih
    exact ih _ (alternate h)

end Pinwheel.Collective.Pointer
