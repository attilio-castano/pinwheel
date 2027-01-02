import Pinwheel.Collective.LayersCover

/-! Every antichain of binary words fits in the middle layer. -/
namespace Pinwheel.Collective.Layers

variable {n k r i j : Nat} {b : Bool}
  {x y : Word} {A B : Family} {L : List Family}

def keep (B : Family) (x : Word) := decide (x ∈ B)

theorem once (ant : Antichain B) (ord : A.Pairwise chain) :
    (A.filter (keep B)).length ≤ 1 := by
  induction A
  · simp
  rename_i x A ih
  obtain ⟨left,right⟩ := List.pairwise_cons.mp ord
  by_cases hx : x ∈ B
  · have tail : A.filter (keep B) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy mem
      have lt := left y hy
      have eq := ant x hx y (of_decide_eq_true mem) lt.1
      exact (Nat.ne_of_lt lt.2) (congrArg weight eq)
    rw [List.filter_cons,tail]
    simp [keep,hx]
  · rw [List.filter_cons,if_neg (by simp [keep,hx])]
    exact ih right

theorem one (ant : Antichain B) (ord : Ladder n A) :
    (A.filter (keep B)).length ≤ (A.filter (middle n)).length := by
  cases A
  · simp
  · obtain ⟨y,m,h⟩ := ord.mid
    exact Nat.le_trans (once ant ord.ordered) (List.length_pos_of_mem
      (List.mem_filter.mpr ⟨m,h⟩))

theorem total (ant : Antichain B) (ord : ∀ A ∈ L, Ladder n A) :
    (L.flatten.filter (keep B)).length ≤ (L.flatten.filter (middle n)).length := by
  induction L
  · simp
  · rename_i A L ih
    rw [List.flatten_cons,List.filter_append,List.filter_append,List.length_append,List.length_append]
    exact Nat.add_le_add (one ant (ord A (by simp)))
      (ih (fun a h => ord a (List.mem_cons_of_mem _ h)))

theorem sperner (size : ∀ x ∈ B, x.length = n) (nd : B.Nodup) (ant : Antichain B) :
    B.length ≤ (layer n).length := by
  have h := total ant (fun _ h => symmetric (n:=n) h) (L:=forest n)
  rw [((covers n).filter _).length_eq,((covers n).filter _).length_eq] at h
  apply Nat.le_trans _ h
  apply nd.length_le_of_subset
  intro x hx
  exact List.mem_filter.mpr ⟨member.mpr (size x hx),decide_eq_true hx⟩

def number (n : Nat) (k : Nat) := ((cube n).filter (fun x => weight x == k)).length

theorem pascal (n k : Nat) :
    number (n+1) (k+1) = number n (k+1) + number n k := by
  simp [number,cube,double,List.filter_append,List.filter_map,Function.comp_def,pref,count]

theorem base (n : Nat) : number n 0 = 1 := by
  induction n
  · rfl
  · rename_i n ih
    have z : (cube n).filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simpa [number,cube,double,List.filter_append,List.filter_map,Function.comp_def,pref,count,z]
      using ih

theorem edges (k : Nat) : number 0 (k+1) = 0 := by
  simp [number,cube,weight]

theorem ten : (layer 10).length = 252 := by
  change number 10 5 = 252
  simp [pascal,base,edges]

end Pinwheel.Collective.Layers
