import Pinwheel.Collective.FlowReplay

/-! At capacity, all active markers after slot zero are forced.
Keep early until the end. Keep late until the penultimate slot. -/
namespace Pinwheel.Collective.Flow.Rigid

open Duplex
open Horizon (early snapshot Related)

variable {ι ρ : Type} {t j k n : Nat} {c d : Nat → Pair} {D : ρ → Nat → Pair}
  {x y : Pair} {u v w : List Pair} {s r : Phase}

def A : Pair := ⟨true,false⟩
def B : Pair := ⟨false,true⟩
def both : Pair := ⟨true,true⟩
def dark (n : Nat) := List.replicate n empty

def KeepA (t : Nat) (c : Nat → Pair) := ∀ j, 0 < j → j < t → (c j).left = true
def KeepB (t : Nat) (c : Nat → Pair) := ∀ j, 0 < j → j+1 < t → (c j).right = true

theorem dark_live : run c d k .live (dark n) = .live := by
  induction n generalizing k
  · rfl
  rename_i n ih
  rw [dark,List.replicate_succ,run,←dark]
  exact ih

theorem early_survives (h : early (run c d k s (dark n)) = true) :
    early s = true ∧ ∀ j, k ≤ j → j < k+n → (c j).left = true := by
  induction n generalizing s k
  · exact ⟨h,fun j _ _ => by omega⟩
  rename_i n ih
  rw [dark,List.replicate_succ,run,←dark] at h
  obtain ⟨e,b⟩ := ih h
  rw [Horizon.bit] at e
  simp [empty] at e
  refine ⟨e.1,?_⟩
  intro j l u
  by_cases x : j = k
  · exact x.symm ▸ e.2
  exact b j (by omega) (by omega)

theorem late_survives (a : hold s = .late) (h : run c d k s (dark n) ≠ .live) :
    ∀ j, k ≤ j → j < k+n → (c j).right = true := by
  induction n generalizing s k
  · intro j l u; omega
  rename_i n ih
  rw [dark,List.replicate_succ,run,←dark] at h
  have y : (c k).right = true := by
    cases e : (c k).right
    · have z : update s empty (c k) (d k) = .live := by cases s <;> simp_all [update,hold,empty]
      rw [z,dark_live] at h
      contradiction
    rfl
  have x : hold (update s empty (c k) (d k)) = .late := by cases s <;> simp_all [update,hold,empty]
  intro j l u
  by_cases eq : j = k
  · rwa [eq]
  exact ih x h j (by omega) (by omega)

theorem Full.keepA (h : Full t c D) : KeepA t c := by
  cases t
  · intro j l u; omega
  rename_i n
  have e : snapshot (A::dark n) ≠ snapshot (dark (n+1)) := by
    rw [snapshot,dark,dark,Horizon.zeros,Horizon.zeros]
    decide +kernel
  obtain ⟨i,r⟩ := h.test _ _ (by simp [dark]) (by simp [dark]) e
  rw [bit,run,bit,dark_live] at r
  simp only [show early .live = false by rfl, ne_eq,Bool.not_eq_false] at r
  obtain ⟨_,k⟩ := early_survives r
  intro j l u
  exact k j l (by omega)

theorem Full.keepB (h : Full t c D) : KeepB t c := by
  cases t
  · intro j l u; omega
  rename_i n
  cases n
  · intro j l u; omega
  rename_i n
  let xs := dark n ++ [A]
  have e : snapshot (empty::xs) ≠ snapshot (B::xs) := by
    simp [xs,snapshot,Horizon.extendsAt,A,empty,B]
  obtain ⟨i,r⟩ := h.test _ _ (by simp [xs,dark]) (by simp [xs,dark]) e
  have b : run c (D i) 1 (update .live B (c 0) (D i 0)) (dark n) ≠ .live := by
    intro eq
    rw [bit,bit,run,run,append,append,eq] at r
    change early (run _ _ _ (run _ _ _ .live _) [A]) ≠ _ at r
    rw [dark_live] at r
    contradiction
  have a : hold (update .live B (c 0) (D i 0)) = .late := by
    cases z : (D i 0).right <;> simp_all [update,B,hold,dark_live]
  intro j l u
  exact late_survives a b j l (by omega)

theorem Full.release (h : Full (n+2) c D) : (c (n+1)).right = false := by
  have e : snapshot (dark n ++ [empty,A]) ≠ snapshot (dark n ++ [B,A]) := by
    simp [Horizon.extendsAt,snapshot,A,empty,B]
  obtain ⟨i,r⟩ := h.test _ _ (by simp [dark]) (by simp [dark]) e
  rw [bit,bit,append,append,dark_live,run,run] at r
  have eq : 0+(dark n).length = n := by simp [dark]
  rw [eq] at r
  have b : (D i n).right = true := by
    cases z : (D i n).right
    · simp [B,empty,run,update,z] at r
    rfl
  obtain ⟨y,v⟩ := h.close (dark n ++ [B]) (by simp [dark])
  have u := v i
  rw [List.append_assoc,append,dark_live,eq] at u
  cases a : (c (n+1)).right
  · rfl
  cases y <;> simp [run,update,B,b,a,hold] at u

end Pinwheel.Collective.Flow.Rigid
