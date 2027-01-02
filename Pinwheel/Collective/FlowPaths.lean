import Pinwheel.Collective.FlowQuestion
import Pinwheel.Collective.FlowVote

/-! Branch with two permanent holds per level. The false child itself
supplies the complementary pulse. All questions are preloaded. -/
namespace Pinwheel.Collective.Flow.Question

open Duplex

variable {I V S : Type} {g : List I} {x : I → V} {q : Plan I V} {d k r : Nat}
  {h : List Bool} {s : Pool S} {j : S} {a : Bool}

structure Book (I S : Type) where
  ports : List S
  owner : S → I
  label : S → List Bool

def matchesAt (b : Book I S) (h : List Bool) (j : S) :=
  (b.label j).take h.length = h

def bitAt (b : Book I S) (k : Nat) (j : S) :=
  (b.label j)[k]?.getD false

/-- The book can be sparse. At each node include a copy of each owner
who could actually speak there. Include at least one copy at every leaf. -/
structure Enough (b : Book I S) (g : List I) (q : Plan I V) (d : Nat) : Prop where
  localize : ∀ j ∈ b.ports, b.owner j ∈ g
  long : ∀ j ∈ b.ports, (b.label j).length = d
  cover : ∀ h, h.length = d → ∃ j ∈ b.ports, b.label j = h
  voters : ∀ h : List Bool, h.length < d → ∀ i ∈ g, ∀ v, q h i v = true →
      ∃ j ∈ b.ports, b.owner j = i ∧ matchesAt b h j

def Alive (b : Book I S) (h : List Bool) (s : Pool S) :=
  ∀ j ∈ b.ports, s j = .ready ↔ matchesAt b h j

def test (b : Book I S) (q : Plan I V) (x : I → V) (k : Nat) : Vote S :=
  ⟨fun j => q ((b.label j).take k) (b.owner j) (x (b.owner j)),
   fun j => !bitAt b k j⟩

def reply (b : Book I S) (k : Nat) : Vote S :=
  ⟨fun j => !bitAt b k j,bitAt b k⟩

def cast (v : Vote S) := issue false false v

def active (b : Book I S) (s : Pool S) (v : Vote S) := step b.ports (cast v) s

variable {b : Book I S} {v : Vote S}

theorem future (u : h.length < (b.label j).length) :
    matchesAt b (h ++ [a]) j ↔ matchesAt b h j ∧ bitAt b h.length j = a := by
  simp only [matchesAt,List.length_append,List.length_singleton,bitAt,
    List.take_succ_eq_append_getElem u,List.getElem?_eq_getElem u]
  have m : ((b.label j).take h.length).length = h.length := by simp; omega
  constructor
  · intro k; exact ⟨List.append_inj_left k m,(List.cons.inj (List.append_inj_right k m)).1⟩
  rintro ⟨k,r⟩
  simp only [Option.getD_some] at r
  rw [k,r]

theorem Enough.room (e : Enough b g q d) (u : h.length ≤ d) :
    ∃ j ∈ b.ports, matchesAt b h j := by
  obtain ⟨j,m,p⟩ := e.cover (h ++ List.replicate (d-h.length) false) (by simp; omega)
  exact ⟨j,m,by rw [matchesAt,p,List.take_left]⟩

theorem ready :
    active b s v j = .ready ↔
      s j = .ready ∧ (any b.ports s v.speakers = false ∨ v.listeners j = false) := by
  rw [active,cast,change]
  cases s j <;> simp [effect,free,mark]
  grind

theorem query (e : Enough b g q d) (u : h.length < d) (f : Alive b h s) :
    any b.ports s (test b q x h.length).speakers = ask g q x h := by
  apply Bool.eq_iff_iff.mpr
  rw [any_iff,pulse]
  constructor
  · rintro ⟨j,m,t,r⟩
    have p := (f j m).mp t
    simp only [test,show (b.label j).take h.length = h from p] at r
    exact ⟨_,e.localize j m,r⟩
  rintro ⟨i,m,t⟩
  obtain ⟨j,c,r,p⟩ := e.voters h u i m _ t
  refine ⟨j,c,(f j c).mpr p,?_⟩
  simpa only [test,r,show (b.label j).take h.length = h from p] using t

theorem negative (e : Enough b g q d) (u : h.length < d) (f : Alive b h s) :
    any b.ports (active b s (test b q x h.length)) (reply b h.length).speakers =
      !ask g q x h := by
  apply Bool.eq_iff_iff.mpr
  rw [any_iff]
  simp only [ready,query e u f]
  simp only [reply,test,Bool.not_eq_true',Bool.not_eq_false']
  constructor
  · grind
  intro m
  obtain ⟨j,r,p⟩ := e.room (h:=h++[false]) (by simp; omega)
  obtain ⟨c,k⟩ := (future (by rw [e.long j r]; exact u)).mp p
  exact ⟨j,r,⟨(f j r).mpr c,.inl m⟩,k⟩

theorem select (e : Enough b g q d) (u : h.length < d) (f : Alive b h s) :
    Alive b (h++[ask g q x h]) (active b (active b s (test b q x h.length)) (reply b h.length)) := by
  intro j m
  rw [ready,negative e u f,ready,query e u f,f j m,future (by rw [e.long j m]; exact u)]
  simp only [test,reply]
  grind

end Pinwheel.Collective.Flow.Question
