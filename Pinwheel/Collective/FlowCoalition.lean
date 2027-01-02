import Pinwheel.Collective.FlowPrice
import Pinwheel.Collective.FlowPivot

/-! Restrict a test to any subroster by giving each enabled person a label.
This makes the lower bound usable even with many bidders per role. -/
namespace Pinwheel.Collective.Flow.Screen

variable {ι α : Type} [DecidableEq ι] {g : List ι} {q : List α}
  {x : Mask α} {l : Mask ι} {t : Test ι} {w : List (Test ι)} {f : α → ι}

def restrict (f : α → ι) (t : Test ι) : Test α :=
  ⟨t.fromSet ∘ f,t.target ∘ f,t.renew,t.silent ∘ f⟩

def select (q : List α) (f : α → ι) (x : Mask α) : Mask ι :=
  fun i => q.any fun j => x j && f j == i

theorem select_iff {i : ι} : select q f x i = true ↔ ∃ j ∈ q, x j = true ∧ f j = i := by
  simp [select]

theorem select_yes (c : Covers g) {a : Mask ι} :
    yes g (select q f x) l a = yes q x (l ∘ f) (a ∘ f) := by
  apply Bool.eq_iff_iff.mpr
  rw [yes_iff,yes_iff]
  constructor
  · rintro ⟨i,_,s,p,r⟩
    obtain ⟨j,m,e,rfl⟩ := select_iff.mp s
    exact ⟨j,m,e,p,r⟩
  rintro ⟨j,m,e,p,r⟩
  exact ⟨_,c (f j),select_iff.mpr ⟨j,m,e,rfl⟩,p,r⟩

theorem commute (c : Covers g) : act g (select q f x) l t ∘ f = act q x (l ∘ f) (restrict f t) := by
  rw [act,act,select_yes c]
  simp only [restrict,edit]
  by_cases a : yes q x (l ∘ f) (t.fromSet ∘ f) = true <;> by_cases b : t.renew = true <;>
    simp [a,b] <;> rfl

theorem restrict_walk (c : Covers g) :
    walk g (select q f x) l w ∘ f = walk q x (l ∘ f) (w.map (restrict f)) := by
  induction w generalizing l
  · rfl
  rename_i t w ih
  rw [List.map_cons,walk_cons,walk_cons,ih,commute c]

theorem restrict_clear (c : Covers g) (d : Covers q) :
    Clear (select q f x) (walk g (select q f x) nobody w) ↔ Clear x (walk q x nobody (w.map (restrict f))) := by
  rw [show (nobody : Mask α) = (nobody : Mask ι) ∘ f by rfl,←restrict_walk c]
  constructor
  · intro h j e
    exact h _ (select_iff.mpr ⟨j,d j,e,rfl⟩)
  intro h i p
  obtain ⟨j,_,e,rfl⟩ := select_iff.mp p
  exact h j e

theorem coalition [DecidableEq α] (c : Covers g) (d : Covers q) (r : q.Nodup) (ne : q ≠ [])
    (pass : Clear (select q f everybody) (walk g (select q f everybody) nobody w))
    (fail : ∀ i, ¬ Clear (select q f (without i)) (walk g (select q f (without i)) nobody w)) :
    q.length + 2 ≤ w.length := by
  have h : RequiresAll q (w.map (restrict f)) := ⟨(restrict_clear c d).mp pass,
    fun i e => fail i ((restrict_clear c d).mpr e)⟩
  simpa using minimum h r ne

omit [DecidableEq ι] in
theorem routed {as : List (Mask ι)} {y : Mask ι} (h : Routes g as w everybody)
    (e : seen g y everybody = true) : Clear y (walk g y nobody w) ↔ as.all (seen g y) = true := by
  have a : walk g y nobody w = signal (!as.all (seen g y)) everybody := by
    simpa [signal] using h y true e
  rw [a]
  obtain ⟨i,_,u,_⟩ := seen_iff.mp e
  cases as.all (seen g y)
  · exact iff_of_false (fun t => Bool.noConfusion (t i u)) (by decide)
  exact iff_of_true (fun _ _ => rfl) rfl

variable [DecidableEq α] {a : α → Mask ι}

/-- Pick one input that can answer each question and no other. -/
def Representatives (a : α → Mask ι) (f : α → ι) :=
  ∀ i j, a i (f j) = true ↔ i = j

omit [DecidableEq α] in
theorem response (c : Covers g) (d : Covers q) (h : Representatives a f) (i : α) :
    seen g (select q f x) (a i) = x i := by
  apply Bool.eq_iff_iff.mpr
  rw [seen_iff]
  constructor
  · rintro ⟨p,_,m,r⟩
    obtain ⟨j,_,e,rfl⟩ := select_iff.mp m
    rwa [(h i j).mp r]
  intro v
  exact ⟨_,c (f i),select_iff.mpr ⟨i,d i,v,rfl⟩,(h i i).mpr rfl⟩

theorem sharp (c : Covers g) (d : Covers q) (r : q.Nodup) (h : Representatives a f)
    (two : ∀ i, ∃ j : α, j ≠ i) (ne : q ≠ []) (p : Routes g (q.map a) w everybody) :
    q.length + 2 ≤ w.length := by
  apply coalition (f:=f) c d r ne
  · obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil q ne
    rw [routed p (seen_iff.mpr ⟨_,c (f j),select_iff.mpr ⟨j,m,rfl,rfl⟩,rfl⟩)]
    simp [response c d h,everybody]
  intro i
  obtain ⟨j,m⟩ := two i
  have y : without i j = true := by simp [without,m]
  rw [routed p (seen_iff.mpr ⟨_,c (f j),select_iff.mpr ⟨j,d j,y,rfl⟩,rfl⟩)]
  intro z
  have e := List.all_eq_true.mp z (a i) (List.mem_map_of_mem (d i))
  rw [response c d h] at e
  simp [without] at e

end Pinwheel.Collective.Flow.Screen
