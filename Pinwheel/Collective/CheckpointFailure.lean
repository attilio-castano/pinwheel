import Pinwheel.Collective.CheckpointSelect

/-! On every input causing permanent rejection the same offers have been paid. -/
namespace Pinwheel.Collective.Checkpoint

variable {α : Type} {v : Test} {vs : List Test} {bs cs : List Bool}
  {f : α → Result} {fs : List (α → Result)} {xs : List α} {n : Nat}

def failure : List Test → Nat
  | [] => 0
  | v::vs => v.drive.toNat + if v.stop then 0 else failure vs

def uniform (f : α → Result) := ∃ n, ∀ x, (f x).pass = false → (f x).paid = n

def readAll : List (α → Result) → List α → Result
  | f::fs,x::xs => link (f x) (readAll fs xs)
  | _,_ => unit

structure Rule (α : Type) where
  accept : α → Bool
  bit : Bool

def decideAt : List (Rule α) → List α → Bool
  | p::ps,x::xs => if p.accept x then decideAt ps xs else p.bit
  | _,_ => false

def Fits (fs : List (α → Result)) :=
  ∀ xs, xs.length = fs.length → (readAll fs xs).paid ≤ 1

def Normal (fs : List (α → Result)) := ∃ ps : List (Rule α), ps.length = fs.length ∧
  ∀ xs, xs.length = fs.length → (readAll fs xs).paid = (decideAt ps xs).toNat

theorem same (h : (row vs bs).pass = false) : (row vs bs).paid = failure vs := by
  induction vs generalizing bs
  · simp [row] at h
  rename_i v vs ih
  rw [row] at h ⊢
  rw [failure]
  cases a : v.stop
  · cases u : (bs.headD false && v.test)
    · simp only [a,u,Bool.false_eq_true,if_false,enter] at h ⊢
      rw [ih h]
    · simp only [a,u,Bool.false_eq_true,if_false,if_true] at h
      contradiction
  · simp

theorem samePrice (vs : List Test) (code : α → List Bool) :
    uniform (fun x => row vs (code x)) := by
  exact ⟨failure vs,fun _ h => same h⟩

theorem skips : decideAt (List.replicate n (⟨fun _ => true,false⟩ : Rule α)) xs = false := by
  induction n generalizing xs
  · rfl
  rename_i n ih
  cases xs <;> simp [decideAt,List.replicate_succ,ih]

theorem ends (z : ¬∃ x, (f x).pass = true ∧
      ∃ ys, ys.length = fs.length ∧ 0 < (readAll fs ys).paid) (e : Fits (f::fs)) :
    Normal (f::fs) := by
  let a : Rule α := ⟨fun x => decide ((f x).paid = 0),true⟩
  refine ⟨a :: List.replicate fs.length ⟨fun _ => true,false⟩,by simp,?_⟩
  intro xs l
  have h := e xs l
  cases xs
  · simp at l
  rename_i x xs
  rw [readAll,link] at h ⊢
  rw [decideAt,skips]
  have g : (f x).pass = true → (readAll fs xs).paid = 0 := fun p =>
    Nat.eq_zero_of_not_pos (fun q => z ⟨x,p,xs,Nat.succ.inj l,q⟩)
  cases b : (f x).pass
  · simp [a,b] at h ⊢
    rcases (show (f x).paid = 0 ∨ (f x).paid = 1 by omega) with p|p <;> rw [p] <;> rfl
  · simp [a,b,g b] at h ⊢
    rcases (show (f x).paid = 0 ∨ (f x).paid = 1 by omega) with p|p <;> rw [p] <;> rfl

end Pinwheel.Collective.Checkpoint
