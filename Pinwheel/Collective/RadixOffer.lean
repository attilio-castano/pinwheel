import Pinwheel.Collective.InhibitClear

/-! One binary offer refines the surviving tie. At least one party stays live. -/
namespace Pinwheel.Collective.Radix

open Inhibit

variable {ι : Type} {g : Group ι} {s : States ι} {i : ι} {o : ι → Bool}
  {xs ys : List (ι → Bool)} {k n x y t : Nat}
  {a b : Bool} {u v : List Bool}

def offer (o : ι → Bool) : Command ι := ⟨true,true,o,fun i => !o i⟩

def Live (s : States ι) (i : ι) := muted (s i) = false

def Active (g : Group ι) (s : States ι) := ∃ i ∈ g, Live s i

def top (g : Group ι) (s : States ι) (o : ι → Bool) := yes g (offer o) s

def rest (g : Group ι) (s : States ι) (o : ι → Bool) := next g (offer o) s

def read (xs : List (ι → Bool)) (i : ι) := xs.map fun f => f i

def run (g : Group ι) (s : States ι) (xs : List (ι → Bool)) := play g s (xs.map offer)

theorem one_iff : top g s o = true ↔ ∃ i ∈ g, Live s i ∧ o i = true := by
  simp [top,Live,yes,listens,speaks,offer]

theorem Active.fed (h : Active g s) (o : ι → Bool) : present g (offer o) s = true := by
  simpa [present,offer,listens,Live,Active] using h

theorem head_le (hi : i ∈ g) (live : Live s i) : (o i).toNat ≤ (top g s o).toNat := by
  cases e : o i
  · simp
  · rw [one_iff.mpr ⟨i,hi,live,e⟩]
    exact Nat.le_refl _

theorem keep (h : Active g s) (hi : i ∈ g) :
    Live (rest g s o) i ↔ Live s i ∧ o i = top g s o := by
  unfold Live rest next
  rw [tail_pins,h.fed]
  change (true && (muted (s i) || top g s o && (!o i))) = false ↔ _
  by_cases a : Live s i
  · have u := head_le (o:=o) hi a
    unfold Live at a
    cases e : o i <;> cases f : top g s o <;> simp [a,e,f] at u ⊢
  · unfold Live at a
    cases e : muted (s i) <;> simp [e] at a ⊢

theorem Active.step (h : Active g s) (o : ι → Bool) : Active g (rest g s o) := by
  cases e : top g s o
  · obtain ⟨i,hi,a⟩ := h
    have z := head_le (o:=o) hi a
    refine ⟨i,hi,(keep ⟨i,hi,a⟩ hi).mpr ⟨a,?_⟩⟩
    cases b : o i <;> simp [b,e] at z ⊢
  · obtain ⟨i,hi,a,b⟩ := one_iff.mp e
    exact ⟨i,hi,(keep h hi).mpr ⟨a,b.trans e.symm⟩⟩

theorem Active.finish (h : Active g s) (xs : List (ι → Bool)) : Active g (run g s xs).finish := by
  induction xs generalizing s
  · exact h
  · rename_i o xs ih
    exact ih (h.step o)

theorem answers (g : Group ι) (s : States ι) (o : ι → Bool) (xs : List (ι → Bool)) :
    (run g s (o::xs)).words = top g s o :: (run g (rest g s o) xs).words := by
  rfl

theorem size (g : Group ι) (s : States ι) (xs : List (ι → Bool)) :
    (run g s xs).words.length = xs.length := by
  induction xs generalizing s
  · rfl
  · simp [answers, *]

theorem tie (h : Active g s) (hi : i ∈ g) :
    Live (run g s xs).finish i ↔ Live s i ∧ read xs i = (run g s xs).words := by
  induction xs generalizing s
  · simp [run,play,read]
  rename_i o xs ih
  change Live (run g (rest g s o) xs).finish i ↔ _
  rw [ih (h.step o),keep h hi,answers]
  simp [read, and_assoc]

end Pinwheel.Collective.Radix
