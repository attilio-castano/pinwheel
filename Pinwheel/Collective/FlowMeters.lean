import Pinwheel.Collective.FlowCoverStation

/-! Several fixed masks per job, no access to the providers after the votes. -/
namespace Pinwheel.Collective.Flow.Counters

open Duplex
open Cover (yesA yesB exclusive)

variable {ι α : Type} {g : List ι} {p q : States ι} {i : ι}
    {s t : Phase} {a b : Pair} {w v : List Pair}

structure Test (ι α : Type) where
  mask : α → Pair
  drop : ι → Pair

def alone (w : List Pair) := ∀ a ∈ w, exclusive a

def observe (k : α) : List (Test ι α) → List Pair → Nat
  | j::l, a::w => (meets (j.mask k) a).toNat + observe k l w
  | _, _ => 0

def row (j : Test ι α) (a : Pair) : Cover.Frame ι := (⟨empty,j.drop⟩,a)
def log (l : List (Test ι α)) (w : List Pair) := l.zipWith row w
def change (p : States ι) (j : Test ι α) (a : Pair) : States ι :=
  fun i => update (p i) a full (j.drop i)

def Same (g : List ι) (p : States ι) (l : List (Test ι α)) (w v : List Pair) :=
  ∀ i ∈ g, Cover.Same i (p i) (p i) (log l w) (log l v)

def Solves (g : List ι) (p : States ι) (l : List (Test ι α)) :=
  ∀ ⦃w v⦄, List.length w = l.length → List.length v = l.length →
    (∀ k, observe k l w = observe k l v) → Same g p l w v → alone w → alone v

def ready (g : List ι) (p : States ι) := g.filter (fun i => !off (p i))
def old (g : List ι) (p : States ι) := ∀ i ∈ g, p i ≠ .a4
def sees (g : List ι) (p : States ι) (j : Test ι α) (a : Pair) :=
  ∃ i ∈ g, p i = .live ∧ off (change p j a i) = true

variable {j : Test ι α} {l : List (Test ι α)}

theorem yes_a : exclusive yesA := by
  exact Bool.noConfusion

theorem yes_b : exclusive yesB := by
  exact Bool.noConfusion

theorem alone_cons : alone (a::w) ↔ exclusive a ∧ alone w := by
  simp [alone]

theorem records : log (j::l) (a::w) = row j a :: log l w := by
  rfl

theorem Same.step (e : Same g (change p j a) l w v) :
    Same g p (j::l) (a::w) (a::v) := by
  intro i m
  rw [records,records]
  exact Cover.Same.next rfl (e i m)

theorem Solves.tail (e : Solves g p (j::l)) (x : exclusive a) :
    Solves g (change p j a) l := by
  intro w v b c y z t
  have h := e (w:=a::w) (v:=a::v) (by simp [b]) (by simp [c])
    (fun k => by rw [observe,observe,y]) z.step (alone_cons.mpr ⟨x,t⟩)
  exact (alone_cons.mp h).2

theorem no_early : old g (change p j yesB) := by
  intro i m
  unfold change
  cases p i <;> grind [update,full,yesB]

theorem started (h : off (change p j a i) = false) : p i = .live := by
  change off (Cover.advance i (p i) (row j a)) = false at h
  rw [Cover.advance_spent] at h
  simpa [off] using (Bool.or_eq_false_iff.mp h).1

theorem included :
    (ready g (change p j a)).Sublist (ready g p) := by
  have e : (ready g (change p j a)).filter (fun i => !off (p i)) = ready g (change p j a) := by
    apply List.filter_eq_self.mpr
    intro i h
    have t := (List.mem_filter.mp h).2
    change (!off (change p j a i)) = true at t
    have m := started (p:=p) (i:=i) (j:=j) (a:=a) (by simpa using t)
    rw [m]
    rfl
  rw [←e]
  exact List.filter_sublist.filter _

theorem decreases (h : sees g p j a) :
    (ready g (change p j a)).length < (ready g p).length := by
  obtain ⟨i,b,d,e⟩ := h
  apply Nat.lt_of_not_ge
  intro y
  have r := included.eq_of_length_le y
  have f : i ∈ ready g (change p j a) := by
    rw [r]
    exact List.mem_filter.mpr ⟨b,by simp [d,off]⟩
  simp [ready,e] at f

end Pinwheel.Collective.Flow.Counters
