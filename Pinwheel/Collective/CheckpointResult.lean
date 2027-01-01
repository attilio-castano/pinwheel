import Pinwheel.Collective.ValuationParity

/-! Read the fee from one block. Earlier failure suppresses the entire future. -/
namespace Pinwheel.Collective.Checkpoint

structure Result where
  pass : Bool
  paid : Nat
  unspent : Nat
  deriving DecidableEq, Repr

structure Test where
  drive : Bool
  test : Bool
  stop : Bool
  deriving DecidableEq, Repr

variable {x y z : Result} {b u : Bool} {v : Test} {vs : List Test} {bs : List Bool}

def unit : Result := ⟨true,0,0⟩

def link (x y : Result) :=
  if x.pass then Result.mk y.pass (x.paid+y.paid) (x.unspent+y.unspent) else x

def enter (b : Bool) (x : Result) :=
  Result.mk x.pass (b.toNat+x.paid) (1+x.unspent)

def row : List Test → List Bool → Result
  | [], _ => ⟨true,0,1⟩
  | v::vs,bs =>
    if v.stop then ⟨false,v.drive.toNat,0⟩
    else if bs.headD false && v.test then ⟨true,v.drive.toNat,1⟩
    else enter v.drive (row vs bs.tail)

theorem linkLeft : link unit x = x := by
  simp [link,unit]

theorem linkRight : link x unit = x := by
  cases x with | mk b r d => cases b <;> simp [link,unit]

theorem assoc : link (link x y) z = link x (link y z) := by
  cases u : x.pass <;> cases v : y.pass <;> simp [link,u,v,Nat.add_assoc]

theorem carry : (link x y).pass = (x.pass && y.pass) := by
  cases u : x.pass <;> simp [link,u]

theorem leftZero (h : x.pass = false) : link x y = x := by
  simp [link,h]

theorem orderMatters : ∃ a b, link a b ≠ link b a := by
  exact ⟨⟨true,1,1⟩,⟨false,0,0⟩,by decide⟩

theorem bounded : (row vs bs).paid ≤ vs.length ∧ (row vs bs).unspent ≤ vs.length+1 := by
  induction vs generalizing bs
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  rename_i v vs ih
  obtain ⟨a,b⟩ := ih (bs:=bs.tail)
  have c := Bool.toNat_le v.drive
  rw [row,List.length_cons]
  split
  · simp only
    omega
  split <;> simp only [enter] <;> omega

end Pinwheel.Collective.Checkpoint
