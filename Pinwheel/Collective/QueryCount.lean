import Pinwheel.Collective.QueryCanonical

/-! Repetition-free enumeration by fibers, with a size variable for each
support. Keep both the path count and the number of marks symbolic. -/
namespace Pinwheel.Collective.Query

open Classical Crossing

variable {A B X : Type} {n k m d : Nat} {f : Rows n → A}
variable {s : Rows n} {i : Fin n} {j : Fin k}

theorem reindex (whole : Whole A n) (e : A → B) (inj : Function.Injective e)
    (onto : Function.Surjective e) : Whole B n := by
  obtain ⟨l,nodup,rfl,all⟩ := whole
  refine ⟨l.map e,Crossing.image nodup (fun _ _ _ _ h => inj h),by simp,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact List.mem_map.mpr ⟨x,all x,rfl⟩

theorem elems.index (s : Rows n) :
    ∃ e : Fin (size s) → {i // s i}, Function.Injective e ∧ Function.Surjective e := by
  let e : Fin (size s) → {i // s i} := fun a =>
    ⟨(elems s).get a,elems.mem.mp (List.get_mem _ a)⟩
  refine ⟨e,?_,?_⟩
  · intro a b h
    exact Fin.ext ((List.getElem_inj (nodup s)).mp (congrArg Subtype.val h))
  intro x
  obtain ⟨a,h⟩ := List.mem_iff_get.mp (elems.mem.mpr x.property)
  exact ⟨a,Subtype.ext h⟩

theorem labels (f : Rows n → A) (p : Rows n) (m : Nat) :
    Whole (Label f p m) (size (Private f p)*m) := by
  obtain ⟨e,inj,onto⟩ := elems.index (Private f p)
  exact (reindex (Pairs.fins _) e inj onto).prod (Pairs.fins m)

theorem paths (s : Rows n) (k : Nat) : Whole (Path s k) (k^size s) := by
  obtain ⟨e,inj,onto⟩ := elems.index s
  obtain ⟨a,undo⟩ := axiomOfChoice onto
  have inv (i) : a (e i) = i := inj (undo _)
  apply reindex ((Pairs.fins k).arrows (size s)) (fun h j => h (a j))
  · intro u v eq
    funext i
    simpa only [inv] using congrFun eq (e i)
  intro q
  exact ⟨fun i => q (e i),funext fun j => congrArg q (undo j)⟩

def Count (p : X → Prop) (r : Nat) :=
  ∃ l : List X, l.Nodup ∧ l.length = r ∧ ∀ x, x ∈ l ↔ p x

noncomputable def subsets (n : Nat) := (Whole.masks n).choose

noncomputable def total (w : Rows n → Nat) := ((subsets n).map w).sum

theorem enumerate (u : Whole B m) (p : A → Prop) (e : B → A) (inj : Function.Injective e)
    (all : ∀ x, p x ↔ ∃ b, e b = x) : Count p m := by
  obtain ⟨l,nd,rfl,cover⟩ := u
  refine ⟨l.map e,Crossing.image nd (fun _ _ _ _ h => inj h),by simp,?_⟩
  intro x
  simp [all,cover]

theorem disjoint {p q : X → Prop} (a : Count p m) (b : Count q n)
    (ne : ∀ x, p x → q x → False) : Count (fun x => p x ∨ q x) (m+n) := by
  obtain ⟨u,nd,rfl,mem⟩ := a
  obtain ⟨v,uniq,rfl,inV⟩ := b
  refine ⟨u++v,List.nodup_append.mpr ⟨nd,uniq,?_⟩,by simp,?_⟩
  · rintro x on _ hit rfl; exact ne x ((mem x).mp on) ((inV x).mp hit)
  simp [mem,inV]

theorem fibers (row : X → A) (cost : A → Nat)
    (each : ∀ s, Count (fun x => row x = s) (cost s))
    (l : List A) (nd : l.Nodup) : Count (fun x => row x ∈ l) (l.map cost).sum := by
  induction l
  · exact ⟨[],List.nodup_nil,by simp,by simp⟩
  rename_i s t ih
  obtain ⟨out,uniq⟩ := List.nodup_cons.mp nd
  simp only [List.map_cons,List.sum_cons,List.mem_cons]
  apply disjoint (each s) (ih uniq)
  exact fun x eq mem => out (eq ▸ mem)

theorem counted (row : X → Rows n) (cost : Rows n → Nat)
    (each : ∀ s, Count (fun x => row x = s) (cost s)) : Whole X (total cost) := by
  have h := (Whole.masks n).choose_spec
  obtain ⟨l,nd,len,all⟩ := fibers row cost each (subsets n) h.1
  exact ⟨l,nd,len,fun x => (all x).mpr (h.2.2 _)⟩

end Pinwheel.Collective.Query
