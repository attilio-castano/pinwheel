import Pinwheel.Collective.RectangleRoster

/-! A separate listener for every occurrence, including duplicates in one group. -/
namespace Pinwheel.Collective.Rectangle

open Standings (Field Member Column)
variable {j k n : Nat} {ls : List (List Box)} {l : List Box} {x y : Label}

inductive Port where
  | high | low | cover
  | listener (slot index : Nat) (r : Box)

variable {i : Port}

def reader : Field Port
  | .listener .. => true
  | _ => false

def sender : Field Port
  | .high | .low => true
  | _ => false

def question : Port → Box
  | .listener _ _ r => r
  | _ => whole

def atSlot (j : Nat) : Field Port
  | .listener k _ _ => k == j
  | _ => false

def subset (j : Nat) (l : List Box) :=
  List.ofFn fun k : Fin l.length => Port.listener j k.val l[k]

def listeners : Nat → List (List Box) → List Port
  | _,[] => []
  | j,l::ls => subset j l ++ listeners (j+1) ls

def wiring (ls : List (List Box)) :=
  Port.high :: Port.low :: Port.cover :: listeners 0 ls

def groups (j m : Nat) := (List.range' j m).map atSlot

theorem eachBox : (subset j l).map question = l := by
  simp [subset,List.map_ofFn,Function.comp_def,question]

theorem separatePorts : (subset j l).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro s t a b h
  simp [subset,Nat.ne_of_lt h]

theorem assigned (e : i ∈ subset j l) : atSlot k i = (j == k) ∧ reader i = true := by
  obtain ⟨s,rfl⟩ := List.mem_ofFn.mp e
  exact ⟨rfl,rfl⟩

theorem futureSlot (e : i ∈ listeners j ls) : reader i = true ∧ ∀ k < j, atSlot k i = false := by
  induction ls generalizing j
  · simp [listeners] at e
  rename_i l ls ih
  rw [listeners] at e
  rcases List.mem_append.mp e with u|u
  · exact ⟨(assigned (k:=j) u).2,fun k h => (assigned u).1.trans (by simp [Nat.ne_of_gt h])⟩
  obtain ⟨b,v⟩ := ih u
  exact ⟨b,fun k h => v k (by omega)⟩

theorem named : (listeners j ls).Nodup := by
  induction ls generalizing j
  · exact List.nodup_nil
  rename_i l ls ih
  rw [listeners,List.nodup_append]
  refine ⟨separatePorts,ih,?_⟩
  rintro p a _ b rfl
  have z := (futureSlot b).2 j (by omega)
  simpa [z] using (assigned (k:=j) a).1

theorem portsNeeded : (wiring ls).length = offers ls + 3 := by
  have e (j : Nat) : (listeners j ls).length = offers ls := by
    induction ls generalizing j
    · rfl
    rename_i l ls ih
    simp [listeners,subset,ih,offers]
  simp [wiring,e]

theorem uniquePorts : (wiring ls).Nodup := by
  have h := fun (i : Port) (m : i ∈ listeners 0 ls) => (futureSlot m).1
  simp only [wiring,List.nodup_cons,List.mem_cons,named]
  have a : reader Port.high = false := rfl
  have b : reader Port.low = false := rfl
  have c : reader Port.cover = false := rfl
  grind

theorem roles : Assignment.Roles (wiring ls) sender reader := by
  constructor
  · intro i _ h
    cases i <;> simp_all [sender,reader]
  exact ⟨.cover,by simp [wiring],rfl,rfl⟩

end Pinwheel.Collective.Rectangle
