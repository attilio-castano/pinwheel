import Pinwheel.Collective.FlowMeters

/-! A final slot without A erases 4 versus 5, while keeping all bills. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}
variable {j : Test ι α} {l : List (Test ι α)}


def Closed (w : List Pair) := ∃ u b, w = u ++ [⟨false,b⟩]

def NoHit (g : List ι) (p : States ι) (j : Test ι α) :=
  ¬sees g p j yesA ∧ ¬sees g p j yesB

theorem Closed.cons (h : Closed w) : Closed (a::w) := by
  obtain ⟨t,r,rfl⟩ := h
  exact ⟨a::t,r,rfl⟩

theorem end_B (n : Nat) : Closed (List.replicate (n+1) yesB) := by
  exact ⟨List.replicate n yesB,true,by rw [List.replicate_succ',yesB]⟩

theorem legal_B (n : Nat) : alone (List.replicate n yesB) := by
  intro y h
  rw [(List.eq_of_mem_replicate h)]
  exact yes_b

theorem sealed_equal (r : hold s = hold t) (e : w.length = l.length) (z : Closed w) :
    Cover.Same i s t (log l w) (log l w) := by
  obtain ⟨u,b,rfl⟩ := z
  induction u generalizing s t l
  · cases l
    · contradiction
    rename_i j l
    have z : l = [] := by simpa using e.symm
    subst l
    rw [List.nil_append,records]
    exact Cover.Same.next (Cover.equal_step r) ⟨Cover.aligned_last r (by rfl),rfl⟩
  rename_i a u ih
  cases l
  · simp at e
  rw [List.cons_append,records]
  exact Cover.Same.next (Cover.equal_step r) (ih (Cover.equal_step r) (Nat.succ.inj e))

theorem no_change (h : ¬sees g p j a) (b : i ∈ g) :
    hold (change p j a i) = hold (p i) := by
  have r : p i = .live → off (change p j a i) ≠ true := fun e m => h ⟨i,b,e,m⟩
  unfold change at *
  cases u : p i <;> grind [update,hold,off,full]

theorem NoHit.still (h : NoHit g p j) (b : i ∈ g) :
    hold (change p j a i) = hold (p i) := by
  have x := no_change h.1 b
  have y := no_change h.2 b
  unfold change at *
  cases u : p i <;> grind [update,hold,full,yesA,yesB]

theorem alter (e : w.length = l.length) (z : Closed w) (r : ∀ i ∈ g,
    hold (change p j a i) = hold (change p j b i)) :
    Same g p (j::l) (a::w) (b::w) := by
  intro i m
  rw [records,records]
  exact Cover.Same.next (r i m) (sealed_equal (r i m) e z)

theorem Same.trans {u : List Pair} (x : Same g p l w u) (y : Same g p l u v) : Same g p l w v := by
  exact fun i m => ⟨(x i m).1.trans (y i m).1,(x i m).2.trans (y i m).2⟩

theorem NoHit.mask (h : NoHit g p j) (e : w.length = l.length) (z : Closed w) :
    Same g p (j::l) (a::w) (b::w) := by
  exact alter e z (fun _ m => (h.still m).trans (h.still m).symm)

theorem NoHit.hide (h : NoHit g p j) (e : w.length = l.length) (f : v.length = l.length)
    (z : Closed w) (y : Closed v) (r : Same g (change p j yesB) l w v) :
    Same g p (j::l) (a::w) (b::v) := by
  exact (h.mask e z).trans (r.step.trans (h.mask f y))

theorem missing (h : ¬sees g p j a) (e : w.length = l.length) (z : Closed w) :
    Same g p (j::l) (a::w) (empty::w) := by
  apply alter e z
  intro i m
  have u : ¬sees g p j empty := by
    rintro ⟨t,_,r,x⟩
    simp [change,r,off,empty,update] at x
  rw [no_change h m,no_change u m]

end Pinwheel.Collective.Flow.Counters
