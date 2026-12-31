import Pinwheel.Collective.PackingEmit
import Pinwheel.Collective.RepairExistence

/-! The basis hypotheses hold for every list of at least two pairwise coprime nonunit periods. -/
namespace Pinwheel.Collective.Packing

open Cycle Stages Cadence Repair

variable {L d x y z j m n : Nat} {e : Nat → Nat} {s t r D : List Nat}
  {w : List Bool} {bs cs : List (List Nat)}

def Nonunits (D : List Nat) := ∀ x ∈ D, 1 < x

theorem copProd (h : ∀ x ∈ D, d.Coprime x) : d.Coprime D.prod := by
  induction D
  · exact Nat.coprime_one_right _
  rename_i x D ih
  rw [List.prod_cons]
  exact (h _ (by simp)).mul_right (ih (fun y hy => h _ (by simp [hy])))

theorem apartProd (cop : D.Pairwise Nat.Coprime) (hd : d ∈ D) :
    d.Coprime (D.erase d).prod := by
  induction D
  · simp at hd
  rename_i x D ih
  obtain ⟨one,tail⟩ := List.pairwise_cons.mp cop
  by_cases same : x=d
  · subst x
    rw [List.erase_cons_head]
    exact copProd one
  have mem : d ∈ D := (List.mem_cons.mp hd).resolve_left (Ne.symm same)
  rw [List.erase_cons_tail (by simp [same]),List.prod_cons]
  exact (one _ mem).symm.mul_right (ih tail mem)

theorem prodRule (cop : D.Pairwise Nat.Coprime) (n : Nat) :
    D.prod ∣ n ↔ ∀ d ∈ D, d ∣ n := by
  induction D
  · simp
  rename_i x D ih
  obtain ⟨one,tail⟩ := List.pairwise_cons.mp cop
  have eq := Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr (copProd one).gcd_eq_one))
  rw [List.prod_cons,← eq,Nat.lcm_dvd_iff,ih tail]
  simp

theorem prodMin (big : Nonunits D) : 0 < D.prod ∧ (0 < D.length → 1 < D.prod) := by
  induction D
  · simp
  rename_i x D ih
  have one := big x (by simp)
  have pos := (ih (fun y hy => big _ (by simp [hy]))).1
  rw [List.prod_cons]
  have := Nat.le_mul_of_pos_right x pos
  omega

theorem nodup (cop : D.Pairwise Nat.Coprime) (big : Nonunits D) : D.Nodup := by
  induction D
  · simp
  rename_i x D ih
  obtain ⟨one,tail⟩ := List.pairwise_cons.mp cop
  apply List.nodup_cons.mpr
  refine ⟨?_,ih tail (fun y hy => big _ (by simp [hy]))⟩
  intro mem
  have := (one x mem).eq_one_of_dvd (Nat.dvd_refl _)
  have := big _ (List.mem_cons_self ..)
  omega

theorem prodErase (hd : d ∈ D) : D.prod = d*(D.erase d).prod := by
  induction D
  · simp at hd
  rename_i x D ih
  by_cases same : x=d
  · simp [same]
  rw [List.erase_cons_tail (by simp [same]),List.prod_cons,List.prod_cons,ih ((List.mem_cons.mp hd).resolve_left (Ne.symm same))]
  exact Nat.mul_left_comm ..

theorem witness (cop : D.Pairwise Nat.Coprime) (big : Nonunits D) (many : 1 < D.length)
    (hd : d ∈ D) : ∃ x, 3 ≤ x ∧ x < D.prod ∧ d ∣ x-1 ∧ (D.erase d).prod ∣ x := by
  have one := big _ hd
  have rest := apartProd cop hd
  have two := (prodMin (D := D.erase d) (fun y hy => big _ (List.erase_subset hy))).2
    (by rw [List.length_erase_of_mem hd]; omega)
  have miss : Apart d (D.erase d).prod :=
    ⟨fun div => by have := rest.eq_one_of_dvd div; omega,
     fun div => by have := rest.symm.eq_one_of_dvd div; omega⟩
  obtain ⟨α,β,h⟩ := miss.weights
  have eq : d.lcm (D.erase d).prod = D.prod := by
    rw [Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr rest.gcd_eq_one)),← prodErase hd]
  have left := h.dk
  have right := h.kd
  have small := h.small
  rw [rest.gcd_eq_one,Nat.one_mul] at left right small
  rw [eq] at small
  have total := h.total
  rw [eq] at total
  have le := Nat.le_of_dvd h.pos right
  have div := Nat.dvd_sub ((prodRule cop D.prod).mp (Nat.dvd_refl _) _ hd) left
  rw [show D.prod-β = α-1 by omega] at div
  have := Nat.le_of_dvd (show 0 < α-1 by omega) div
  exact ⟨α,by omega,small,div,right⟩

theorem basis (cop : D.Pairwise Nat.Coprime) (big : Nonunits D) (many : 1 < D.length) :
    ∃ e, Basis D D.prod e := by
  let f := fun d => if hd : d ∈ D then Classical.choose (witness cop big many hd) else 0
  have weights : ∀ d ∈ D, 3 ≤ f d ∧ f d < D.prod ∧ d ∣ f d-1 ∧ (D.erase d).prod ∣ f d := by
    intro d hd
    dsimp only [f]
    rw [dif_pos hd]
    exact Classical.choose_spec (witness cop big many hd)
  refine ⟨f,nodup cop big,(prodMin big).1,fun d hd => by have := big d hd; omega,
    prodRule cop,fun d hd => (weights d hd).1,fun d hd => (weights d hd).2.1,
    fun d hd => (weights d hd).2.2.1,?_⟩
  intro d hd x hx ne
  apply Nat.dvd_trans _ (weights x hx).2.2.2
  exact ⟨_,prodErase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hd)⟩

end Pinwheel.Collective.Packing
