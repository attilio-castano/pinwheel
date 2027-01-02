import Pinwheel.Collective.FlowColumn
import Pinwheel.Collective.AdmitJob

/-! Record cumulative marks and private vetoes in place.
Each reporter may flag its own job or any earlier job.
The controller has a dummy first contact after the end. -/
namespace Pinwheel.Collective.Flow.Repair

open Duplex
open Screen (Mask nobody everybody enroll)
open Admit (Graph Request)

variable {n j k : Nat} {a r : Request} {b e : Graph}

abbrev Site (n : Nat) := Option (Fin n)

def group (n : Nat) := (List.finRange n).map some ++ [none]

def jobs (n : Nat) (r : Request) : Mask (Site n)
  | none => true
  | some i => r i.val

def vetoed (n : Nat) (b : Graph) (j : Nat) :=
  (List.finRange n).any (fun i => decide (j ≤ i.val) && b i.val j)

def confirmed (n : Nat) (a : Request) (j : Nat) :=
  ((List.range (n+1)).drop (j+1)).any a

def retries (n : Nat) (a : Request) (b : Graph) : Request :=
  fun j => vetoed n b j || !confirmed n a j

def source (n : Nat) (a : Request) (b : Graph) (j : Nat) : Site n → Offer
  | none => if a j then .left else .silent
  | some i => if decide (j ≤ i.val) && b i.val j then .right else .silent

def calls (n : Nat) (a : Request) (b : Graph) :=
  (List.range (n+1)).map (source n a b)

def atSite (n : Nat) : Site n → Horizon.Address (n+2)
  | none => .inl ⟨n+1,by omega⟩
  | some i => .inr ⟨i.val,by omega⟩

def log (n : Nat) (a : Request) (b : Graph) := Place.send (atSite n) (calls n a b)

def history (n : Nat) (a : Request) (b : Graph) :=
  (List.range (n+1)).map (fun j => Pair.mk (a j) (vetoed n b j))

theorem vote :
    Horizon.choice (group n) everybody (source n a b j) = ⟨a j,vetoed n b j⟩ := by
  have h (i : Fin n) : (source n a b j (some i) == .left) = false := by
    rw [source]
    split <;> rfl
  have g (i : Fin n) : (source n a b j (some i) == .right) = (decide (j ≤ i.val) && b i.val j) := by
    simp [source]
    grind
  simp only [Horizon.choice,group,List.any_append,List.any_map,Function.comp_def,everybody,
    Bool.true_and,h,g]
  cases y : a j <;> simp [source,y,vetoed]

theorem trace :
    (calls n a b).map (Horizon.choice (group n) everybody) = history n a b := by
  simp [calls,history,List.map_map,Function.comp_def,vote]

theorem time : (log n a b).length = n+1 := by
  rw [log,Place.size]
  simp [calls]

theorem placed : Place.Timely (atSite n) (calls n a b) := by
  intro j h i u
  unfold calls at h ⊢
  simp at h
  rw [List.getElem_map,List.getElem_range]
  cases i
  · simp [Horizon.pos,atSite] at u
    omega
  rename_i i
  change i.val < j at u
  simp [source,Nat.not_le_of_lt u]

theorem ended : Place.Ended (group n) (calls n a b) := by
  intro j h e
  unfold calls at e h ⊢
  simp at e
  rw [List.getElem_map,List.getElem_range,vote,e]
  simp [vetoed]
  omega

theorem confirmed_iff :
    confirmed n a j = true ↔ ∃ k, j < k ∧ k ≤ n ∧ a k = true := by
  rw [confirmed,List.any_eq_true]
  constructor
  · rintro ⟨k,m,e⟩
    obtain ⟨v,h,rfl⟩ := List.mem_drop_iff_getElem.mp m
    rw [List.getElem_range] at e
    simp at h
    exact ⟨j+1+v,by omega,by omega,e⟩
  rintro ⟨k,l,u,e⟩
  refine ⟨k,List.mem_drop_iff_getElem.mpr ⟨k-(j+1),by simp; omega,?_⟩,e⟩
  rw [List.getElem_range]
  omega

theorem vetoed_iff :
    vetoed n b j = true ↔ ∃ i, j ≤ i ∧ i < n ∧ b i j = true := by
  simp [vetoed]
  constructor
  · rintro ⟨i,h,z⟩
    exact ⟨i.val,h,i.isLt,z⟩
  rintro ⟨i,h,l,z⟩
  exact ⟨⟨i,l⟩,h,z⟩

theorem retry_iff :
    retries n a b j = true ↔ (∃ i, j ≤ i ∧ i < n ∧ b i j = true) ∨
      (∀ k, j < k → k ≤ n → a k = false) := by
  simp [retries,vetoed_iff,← Bool.not_eq_true,confirmed_iff]

theorem suffix {w : List Pair} (h : j < w.length) :
    (Horizon.entry (Horizon.snapshot w) j).right =
      (!w[j].right && Horizon.anyA (w.drop (j+1))) := by
  induction w generalizing j
  · simp at h
  rename_i x w ih
  cases j
  · rw [Horizon.here]; rfl
  rename_i j
  rw [Horizon.later,List.drop_succ_cons,ih (by simpa using h)]
  rfl

theorem retry_bit :
    (fun i => Horizon.reading (n+2) (Horizon.snapshot (history n a b)) (atSite n i)) =
    jobs n (retries n a b) := by
  funext i
  cases i
  · have e := Horizon.boundary (i:=n+1) (Horizon.label (history n a b)) (by simp [history])
    simp [Horizon.reading,jobs,atSite,e,empty]
  rename_i i
  have z : i.val < (history n a b).length := by simp [history]; omega
  simp only [Horizon.reading,atSite,Sum.elim_inr,jobs,suffix z]
  simp [history,Horizon.anyA,←List.map_drop,List.any_map,Function.comp_def,retries,confirmed]

theorem recorded :
    Moves (group n) (forget initial) (log n a b) (enroll (jobs n (retries n a b))) := by
  have h := (placed (n:=n) (a:=a) (b:=b)).register ended
  rw [trace,retry_bit] at h
  exact h

end Pinwheel.Collective.Flow.Repair
