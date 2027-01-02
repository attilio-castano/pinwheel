import Pinwheel.Collective.FlowHubRate
import Pinwheel.Collective.QueryCount
import Pinwheel.Collective.PoolingBudget

/-! An alphabet with k instructions has at most (k+1)^t programs
of length up to t. Its action on the entire roster is single valued. -/
namespace Pinwheel.Collective.Flow.Entropy

open Crossing Colors Screen Duplex

variable {C D : Type} {n k t r : Nat}

def Universal (issue : C → Action (Fin n)) (t : Nat) :=
  ∀ f : SetOf n → SetOf n, ∃ w : List C, w.length ≤ t ∧
    ∀ x, Moves (List.finRange n) (enroll x) (w.map issue) (enroll (f x))

theorem arity (n : Nat) : Whole (SetOf n → SetOf n) (2^(n*2^n)) := by
  let l := rows n
  have d : l.Nodup := Four.distinct n
  let e : Fin l.length → SetOf n := l.get
  have su : Function.Surjective e := fun x => List.mem_iff_get.mp (enumerate x)
  obtain ⟨v,right⟩ := Classical.axiomOfChoice su
  have left (i) : v (e i) = i := Fin.ext ((List.getElem_inj d).mp (right _))
  rw [←Colors.size n,Nat.pow_mul]
  apply Query.reindex ((Pairs.flags.arrows n).arrows l.length) (fun h x => h (v x))
  · intro a b eq
    funext i
    simpa only [left] using congrFun eq (e i)
  intro f
  exact ⟨fun i => f (e i),funext fun x => congrArg f (right x)⟩

theorem words (alphabet : Few (fun _ : C => True) k) :
    Few (fun w : List C => w.length ≤ t) ((k+1)^t) := by
  induction t
  · exact ⟨[[]],by simp,by simp⟩
  rename_i t ih
  obtain ⟨a,z,h⟩ := alphabet
  obtain ⟨l,m,p⟩ := ih
  refine ⟨[] :: (grid a l).map (fun b => b.1 :: b.2),?_,?_⟩
  · rw [List.length_cons,List.length_map,grid.length,Nat.pow_succ,Nat.mul_succ,Nat.mul_comm _ k]
    have u := Nat.mul_le_mul z m
    have v : 0 < (k+1)^t := Nat.pow_pos (by omega)
    omega
  rintro (_|⟨x,w⟩) e
  · simp
  rw [List.length_cons] at e
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(x,w),grid.mem.mpr ⟨h x trivial,p w (by omega)⟩,rfl⟩)

variable {issue : C → Action (Fin n)}

theorem capacity (u : Universal issue t) (a : Few (fun _ : C => True) k) :
    2^(n*2^n) ≤ (k+1)^t := by
  obtain ⟨l,len,e⟩ := words (t:=t) a
  let m (w : List C) (x : SetOf n) :=
    enabled (forget (play (List.finRange n) (encode (enroll x)) (w.map issue)).finish)
  obtain ⟨b,unique,r,all⟩ := arity n
  have h : b ⊆ l.map m := by
    intro f _
    obtain ⟨w,s,d⟩ := u f
    refine List.mem_map.mpr ⟨w,e w s,?_⟩
    funext x
    obtain ⟨y,j,q⟩ := d x
    have p := (congrArg Report.finish (j _ decode_encode)).trans q
    exact (congrArg enabled p).trans enter
  have l' := unique.length_le_of_subset h
  rw [List.length_map,r] at l'
  exact Nat.le_trans l' len

theorem bits (u : Universal issue t) (a : Few (fun _ : C => True) k) (s : k+1 ≤ 2^r) :
    n*2^n ≤ r*t := by
  have h := Nat.le_trans (capacity u a) (Nat.pow_le_pow_left s t)
  rw [←Nat.pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem scaled (u : Universal issue t) (a : Few (fun _ : C => True) k)
    (s : k+1 ≤ 2^(n*r)) (h : 0 < n) : 2^n ≤ r*t := by
  have w := bits u a s
  rw [Nat.mul_assoc] at w
  exact Nat.le_of_mul_le_mul_left w h

theorem encode_set {m : Nat} (cover : Whole D m) (e : D → C) (p : Function.Surjective e) :
    Few (fun _ : C => True) m := by
  exact Pairs.cover cover e (fun x _ => p x)

end Pinwheel.Collective.Flow.Entropy
