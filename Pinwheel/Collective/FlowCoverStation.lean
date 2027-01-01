import Pinwheel.Collective.FlowCoverLast

/-! One standby site listens to both providers at its job. Count duplicates during the original slots. -/
namespace Pinwheel.Collective.Flow.Cover

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {s t : Phase}
variable {w u v : List (Frame ι)} {x y : Frame ι}
  {l : List (Job ι)} {z : Job ι}

def station [DecidableEq ι] (i : ι) : Job ι :=
  ⟨full,fun j => if j = i then full else empty⟩

def words [DecidableEq ι] (g : List ι) := g.map station

def observed (g : List ι) (w : List (Frame ι)) :=
  score w = 0 ∧ ∀ i ∈ g, spent w i = true

theorem answers :
    off (finish i s w) = (off s || w.any (fun x => hit x i)) := by
  induction w generalizing s
  · simp [finish,taps,follow]
  rename_i x w ih
  rw [cons,ih,advance_spent,List.any_cons,Bool.or_assoc]

theorem busy : spent (x::w) i = (hit x i || spent w i) := by
  simp only [spent,answers,List.any_cons]
  rfl

theorem equivalent (a : Same i .live .live w v) : spent w i = spent v i := by
  exact Share.project_off (fine:=false) a.1

variable [DecidableEq ι] {j : ι} {f : Pair}

theorem hears : hit (station j,f) i =
    if i = j then (f.left || f.right) else false := by
  rcases f with ⟨a,b⟩
  by_cases h : i = j <;> cases a <;> cases b <;>
    simp only [hit,advance,station,h,ite_true,ite_false] <;> rfl

theorem absent (h : w.map Prod.fst = words g) (e : i ∉ g) : spent w i = false := by
  simp only [spent,answers]
  suffices w.any (fun x => hit x i) = false by rw [this]; rfl
  simp
  rintro j f q
  have t : j ∈ words g := h ▸ List.mem_map.mpr ⟨(j,f),q,rfl⟩
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp t
  simp [hears,show i ≠ k by rintro rfl; contradiction]

theorem used (h : w.map Prod.fst = words g) (e : i ∉ g) :
    spent ((station i,f)::w) i = (f.left || f.right) := by
  rw [busy,hears,if_pos rfl,absent h e,Bool.or_false]

theorem no_extra :
    (meets full f = false ∧ (f.left || f.right) = true) ↔ exclusive f := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> simp [meets,full,exclusive]

theorem next_job (h : w.map Prod.fst = words g) (e : i ∉ g) :
    observed (i::g) ((station i,f)::w) ↔ exclusive f ∧ observed g w := by
  have q (j : ι) (t : j ∈ g) : spent ((station i,f)::w) j = spent w j := by
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [busy,hears,ne]
  rw [observed,List.forall_mem_cons,used h e]
  have y : (∀ j ∈ g, spent ((station i,f)::w) j = true) ↔ ∀ j ∈ g, spent w j = true := by
    exact forall_congr' fun j => forall_congr' fun m => by rw [q j m]
  rw [y,←no_extra,observed]
  simp [score,station]
  grind

theorem correct (n : g.Nodup) (h : w.map Prod.fst = words g) :
    observed g w ↔ Valid w := by
  induction g generalizing w
  · simp [words] at h
    simp [h,observed,score,Valid]
  rename_i i g ih
  cases w
  · simp [words] at h
  rename_i x w
  rcases x with ⟨m,f⟩
  obtain ⟨e,n⟩ := List.nodup_cons.mp n
  simp only [words,List.map_cons,List.cons.injEq] at h
  obtain ⟨rfl,h⟩ := h
  rw [next_job h e,ih n h,valid_cons]

theorem sufficient (n : g.Nodup) : Solves g (words g) := by
  intro w v a b c d e
  obtain ⟨m,u⟩ := (correct n a).mpr e
  exact (correct n b).mp ⟨c.symm.trans m,fun i h =>
    (equivalent (d i h)).symm.trans (u i h)⟩

end Pinwheel.Collective.Flow.Cover
