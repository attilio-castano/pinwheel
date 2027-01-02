import Pinwheel.Collective.FlowMetersPaid

/-! One fresh listener for B and a spare from the past for A. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable [DecidableEq ι] {j : ι} {r : List ι}

def visit (j : ι) (r : List ι) : Test ι Empty :=
  ⟨Empty.elim,fun i => ⟨decide (i ∉ j::r),decide (i = j)⟩⟩

def remember : List ι → List (Test ι Empty)
  | [] => []
  | j::r => visit j r :: remember r

structure Open (g : List ι) (p : States ι) (r : List ι) : Prop where
  earlier : ∃ i ∈ g, i ∉ r ∧ p i = .live
  later : ∀ i ∈ r, i ∈ g ∧ p i = .live

theorem length (r : List ι) : (remember r).length = r.length := by
  induction r <;> simp_all [remember]

theorem hearsA (x : i ∉ j::r) (m : p i = .live) :
    off (change p (visit j r) a i) = a.left := by
  have e : i ≠ j := by simp at x; exact x.1
  simp at x
  simp [change,visit,x.2,e,m,update]
  cases a.left <;> rfl

theorem hearsB (m : p j = .live) :
    off (change p (visit j r) a j) = a.right := by
  simp [change,visit,m,update]
  cases a.right <;> rfl

theorem unchanged (x : i ∈ r) (n : j ∉ r) (m : p i = .live) :
    change p (visit j r) a i = .live := by
  have e : i ≠ j := by rintro rfl; contradiction
  simp [change,visit,x,e,m,update]

theorem Open.next (h : Open g p (j::r)) (n : j ∉ r) (x : exclusive a) :
    Open g (change p (visit j r) a) r := by
  constructor
  · by_cases k : a.left = true
    · have b : a.right = false := by grind [exclusive]
      obtain ⟨m,t⟩ := h.later j List.mem_cons_self
      exact ⟨j,m,n,by simp [change,visit,update,t,b]⟩
    obtain ⟨i,m,f,y⟩ := h.earlier
    simp only [List.mem_cons,not_or] at f
    exact ⟨i,m,f.2,by simp [change,visit,update,y,k,f.1]⟩
  intro i e
  obtain ⟨m,t⟩ := h.later i (List.mem_cons_of_mem _ e)
  exact ⟨m,unchanged e n t⟩

theorem head (o : Open g p (j::r))
    (e : w.length = (remember r).length) (f : v.length = (remember r).length)
    (h : Bills g p (remember (j::r)) (a::w) (b::v)) : a = b := by
  obtain ⟨i,m,n,k⟩ := o.earlier
  obtain ⟨c,d⟩ := o.later j List.mem_cons_self
  rw [remember] at h
  have x := h.first e f m
  have y := h.first e f c
  rw [hearsA n k,hearsA n k] at x
  rw [hearsB d,hearsB d] at y
  cases a; cases b; simp_all

theorem reconstruct (o : Open g p r) (n : r.Nodup)
    (e : w.length = (remember r).length) (f : v.length = (remember r).length)
    (h : Bills g p (remember r) w v) (y : alone w) : w = v := by
  induction r generalizing p w v
  · simp [length] at e f; rw [e,f]
  rename_i j r ih
  cases w <;> cases v <;> simp [remember] at e f
  rename_i a w b v
  have u := head o e f h
  subst b
  obtain ⟨m,n⟩ := List.nodup_cons.mp n
  obtain ⟨x,y⟩ := alone_cons.mp y
  exact congrArg (a :: ·) (ih (o.next m x) n e f h.tail y)

theorem zero (n : (j::r).Nodup) : Solves (j::r) cold (remember r) := by
  obtain ⟨e,y⟩ := List.nodup_cons.mp n
  have o : Open (j::r) cold r :=
    ⟨⟨j,List.mem_cons_self,e,rfl⟩,fun _ h => ⟨List.mem_cons_of_mem _ h,rfl⟩⟩
  intro w v a b _ h x
  exact (reconstruct o y a b (fun i m => (h i m).2) x) ▸ x

end Pinwheel.Collective.Flow.Counters
