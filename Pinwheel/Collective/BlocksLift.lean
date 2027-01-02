import Pinwheel.Collective.BlocksFirst

/-! Decode logical phase and residual phase independently. The guard supplies both. -/
namespace Pinwheel.Collective.Blocks

open Cycle

variable {p d q i j k m n r s t : Nat} {u v w : List Bool} {b : Bool}
variable {x y z : List Bool} {F G : Nat → Nat → Nat}

def Shape (p j : Nat) (b : Bool) (u : List Bool) :=
  j < p ∧ u.length = p ∧ (if b then u[j]? = some true else u = off p)

/-- The residual program for a single symbol. A skipped test
leaves the exact offset alone. When eligible, round to the next hit. -/
def residual (p : Nat) (u : List Bool) (q r : Nat) := if q = 0 then act p u r else r

def Correct (p j d : Nat) (w x : List Bool) (F : Nat → Nat → Nat) :=
  w.length = p*x.length ∧ ∀ q r, r ≤ j →
    F q r ≤ j ∧ hits (p*d) (p*q+r) w = hits d q x ∧
    act (p*d) w (p*q+r) = p*act d x q + F q r

theorem Shape.single (s : Shape p j b u) (pos : 0 < d) :
    Correct p j d u [b] (residual p u) := by
  obtain ⟨small,len,mask⟩ := s
  refine ⟨by simpa,?_⟩
  intro q r before
  simp only [residual,hits,cons,nil,Nat.add_zero]
  cases q
  · simp [tick]
    cases b
    · change u = off p at mask
      simp [mask]
      omega
    change u[j]? = some true at mask
    obtain ⟨i,hi,h⟩ := earliest mask before
    have a := (h.pay (Nat.le_of_eq len)).2
    have fit : p ≤ p*d := Nat.le_mul_of_pos_right _ pos
    have step := h.pay (Nat.le_trans (Nat.le_of_eq len) fit)
    simp [Nat.mul_sub]
    omega
  rename_i n
  have active := busy (p*d) (show u.length ≤ p*(n+1)+r by rw [Nat.mul_succ]; omega)
  rw [active.1,active.2]
  simp [tick,Nat.mul_succ]
  omega

theorem Correct.seq (l : Correct p j d u x F) (h : Correct p j d v y G) :
    Correct p j d (u++v) (x++y) (fun q r => G (act d x q) (F q r)) := by
  refine ⟨by rw [List.length_append,List.length_append,l.1,h.1,Nat.mul_add],?_⟩
  intro q r hi
  obtain ⟨bound,c,a⟩ := l.2 q r hi
  obtain ⟨out,e,t⟩ := h.2 (act d x q) (F q r) bound
  rw [hits_append,hits_append,append,append,c,a,e,t]
  exact ⟨out,rfl,rfl⟩

theorem ident (p j d : Nat) : Correct p j d [] [] (fun _ r => r) := by
  exact ⟨by simp,fun _ _ h => ⟨h,rfl,rfl⟩⟩

theorem Correct.offset (l : Correct p j d u x F) (small : j < p) (hi : r ≤ j) (q : Nat) :
    act (p*d) u (p*q+r) / p = act d x q ∧ act (p*d) u (p*q+r) % p = F q r := by
  obtain ⟨bound,_,eq⟩ := l.2 q r hi
  have low : F q r < p := by omega
  rw [eq,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt low,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]
  exact ⟨rfl,rfl⟩

end Pinwheel.Collective.Blocks
