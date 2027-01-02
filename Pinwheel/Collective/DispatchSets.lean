import Pinwheel.Collective.DispatchRoster

/-! Multiply the number of different large invitations by the independent price profiles. -/
namespace Pinwheel.Collective.Dispatch

open Conversation (Tree)

variable {n s k b d₀ t u y N : Nat}
  {V : Fin N → Fleet n k} {z : Fin n} {i : Fin k}

abbrev Choice (n s : Nat) := Pool n × (Nat → Price s)
abbrev Forum (n s : Nat) := Tree (Choice n s) (Matrix n s)

def Answers (T : Forum n s) (k : Nat) :=
  ∀ x a, T.read x a = staffed x a.1 (fun t => some (a.2 t)) k

def Unique (V : Fin N → Fleet n k) := Function.Injective (fun i => (V i).invite)

/-- A Cartesian numbering with the second dimension varying fastest. -/
def firstIndex {u y : Nat} (h : 0 < y) (i : Fin (u*y)) : Fin u :=
  ⟨i.val/y,(Nat.div_lt_iff_lt_mul h).mpr i.isLt⟩

def secondIndex {u y : Nat} (h : 0 < y) (i : Fin (u*y)) : Fin y :=
  ⟨i.val%y,Nat.mod_lt _ h⟩

def cat (i : Fin u) (j : Fin y) : Fin (u*y) :=
  ⟨j.val+y*i.val,by
    have p := Nat.mul_le_mul_left y i.isLt
    rw [Nat.mul_succ,Nat.mul_comm y u] at p
    omega⟩

theorem cat_indices (h : 0 < y) (i : Fin (u*y)) :
    cat (firstIndex h i) (secondIndex h i) = i := by
  exact Fin.ext (Nat.mod_add_div _ _)

theorem indices (h : 0 < y) (i : Fin u) (j : Fin y) :
    firstIndex h (cat i j) = i ∧ secondIndex h (cat i j) = j := by
  simp [firstIndex,secondIndex,cat,Nat.add_mul_div_left _ _ h,
    Nat.div_eq_of_lt j.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

theorem units (h : 0 < s) : 0 < 2^s-1 := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ s from h)
  omega

variable {T : Forum n s}

def casesOf (k s N : Nat) := N*((2^s-1)^(k+1))

def family (h : 0 < s) (V : Fin N → Fleet n k) (i : Fin (casesOf k s N)) :=
  V (firstIndex (u:=N) (y:=(2^s-1)^(k+1)) (Nat.pow_pos (units h)) i)

def rates (h : 0 < s) (i : Fin (casesOf k s N)) : Scale k s :=
  (bundle (k+1) (2^s-1) (units h)).get (secondIndex (u:=N) (Nat.pow_pos (units h)) i)

theorem choices (h : 0 < s) (z : Unique V) {i j : Fin (casesOf k s N)}
    (l : (family h V i).invite = (family h V j).invite)
    (r : rates h i = rates h j) : i = j := by
  have f := z l
  have u := congrArg (bundle (k+1) (2^s-1) (units h)).put r
  rw [rates,rates,Codes.put_get,Codes.put_get] at u
  have pos : 0 < (2^s-1)^(k+1) := Nat.pow_pos (units h)
  exact (cat_indices (u:=N) pos i).symm.trans
    ((congr (congrArg cat f) u).trans (cat_indices pos j))

theorem volume (h : 0 < s) (z : Unique V) (m : Answers T k) :
    N*(2^s-1)^(k+1) ≤ T.basis.length := by
  let request (i : Fin (casesOf k s N)) : Choice n s := ((family h V i).invite,price (rates h i))
  let matrix (i : Fin (casesOf k s N)) := trial (family h V i) (rates h i)
  have size : N*(2^s-1)^(k+1) = (List.finRange (casesOf k s N)).length := by simp [casesOf]
  rw [size]
  apply diagonals (b:=false) (a:=request) (c:=matrix) (List.nodup_finRange _)
  · intro i _
    rw [m]
    apply vacant.mpr
    exact ⟨fun _ => Nat.le_refl _,Nat.le_refl _⟩
  · intro i _ j _ l u
    rw [m] at l u
    have y := overlap (p:=rates h i) (q:=rates h j) (S:=family h V i) (T:=family h V j) l u
    exact choices h z y.1 y.2

theorem volume_or (h : 0 < s) (z : Unique V) (m : Answers T k) (p : Adaptive d₀ T) :
    N*(2^s-1)^(k+1) ≤ 3^d₀ := by
  exact Nat.le_trans (volume h z m) p.leaves

end Pinwheel.Collective.Dispatch
