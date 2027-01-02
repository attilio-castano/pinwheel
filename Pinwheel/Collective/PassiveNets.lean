import Init

/-! A listener names every output pad on its conductor. This is an
incidence relation, independent of the values driven, their timing, and
the order in which the pads are named. A tied-high input has no drivers. -/
namespace Pinwheel.Collective.Netlist

variable {I D N : Type} {s : I → List D} {input : I → N} {output : D → N}
  {i j : I} {d : D}

/-- The two maps assign conductors to input and output pads. -/
def Realizes (s : I → List D) (input : I → N) (output : D → N) :=
  ∀ i d, d ∈ s i ↔ output d = input i

def Passive (s : I → List D) :=
  ∃ (N : Type) (input : I → N) (output : D → N), Realizes s input output

/-- If any two inputs hear a common driver, they hear all the same drivers. -/
def Consistent (s : I → List D) :=
  ∀ i j, ∀ d ∈ s i, d ∈ s j → ∀ e ∈ s i, e ∈ s j

def group (s : I → List D) (d e : D) :=
  d = e ∨ ∃ i, d ∈ s i ∧ e ∈ s i

/-- On driven inputs, distinct driver sets require distinct nets and
repeated sets necessarily share one. -/
theorem Realizes.same (w : Realizes s input output) (live : d ∈ s i) :
    input i = input j ↔ ∀ e, e ∈ s i ↔ e ∈ s j := by
  constructor
  · intro h e
    rw [w i e,w j e,h]
  intro all
  exact ((w i d).mp live).symm.trans ((w j d).mp ((all d).mp live))

theorem realize (h : Consistent s) : Realizes s (fun i e => e ∈ s i) (group s) := by
  intro i d
  constructor
  · intro di
    funext e
    apply propext
    constructor
    · rintro (rfl | ⟨j,dj,ej⟩)
      · exact di
      exact h j i d dj di e ej
    exact fun ei => Or.inr ⟨i,di,ei⟩
  intro eq
  exact (congrFun eq d).mp (Or.inl rfl)

theorem passive_iff : Passive s ↔ Consistent s := by
  constructor
  · rintro ⟨N,x,y,w⟩ i j d di dj e ei
    have eq := ((w i d).mp di).symm.trans ((w j d).mp dj)
    exact ((w.same di).mp eq e).mp ei
  exact fun h => ⟨D → Prop,_,_,realize h⟩

end Pinwheel.Collective.Netlist
