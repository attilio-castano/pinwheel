import Pinwheel.Collective.ConceptStep

/-! Every maximal closed set omitting a given point requires a separate
group. Conversely these columns suffice on finite sets. -/
namespace Pinwheel.Collective.Concept

open Classical

variable {X G : Type} {r : Context X G} {s t c : Subset X} {x : X}
    {f : Subset X → Subset X}

def Maximal (f : Subset X → Subset X) (x : X) (c : Subset X) :=
  f c = c ∧ ¬c x ∧ ∀ u, f u = u → below c u → ¬u x → u = c

def Essential (f : Subset X → Subset X) (c : Subset X) := ∃ x, Maximal f x c

def Enough (f : Subset X → Subset X) (r : Context X G) :=
  (∀ b, f (column r b) = column r b) ∧
    ∀ c, Essential f c → ∃ b, column r b = c

theorem counterexample (missed : ¬close r s x) :
    ∃ b, r x b ∧ below s (column r b) := by
  apply byContradiction; intro no
  apply missed; intro b on; apply byContradiction; intro m
  exact no ⟨b,on,fun y yes inB => m ⟨y,yes,inB⟩⟩

theorem necessary (eq : close r = f) : Enough f r := by
  subst f; refine ⟨closed r,?_⟩
  rintro u ⟨x,yes,missed,highest⟩
  obtain ⟨b,incident,sub⟩ := counterexample (r := r) (s := u) (x := x) (by rwa [yes])
  exact ⟨b,highest _ (closed r _) sub (fun n => n incident)⟩

theorem extend (tests : List (Subset X)) (closed : f s = s) (out : ¬s x) :
    ∃ c, below s c ∧ f c = c ∧ ¬c x ∧
      ∀ u ∈ tests, f u = u → below c u → ¬u x → u = c := by
  induction tests generalizing s
  · exact ⟨s,below.rfl _,closed,out,by simp⟩
  rename_i u us ih
  by_cases step : f u = u ∧ below s u ∧ ¬u x
  · obtain ⟨z,up,fixed,missing,maximal⟩ := ih step.1 step.2.2
    refine ⟨z,step.2.1.trans up,fixed,missing,?_⟩; intro w mem a b d
    rcases List.mem_cons.mp mem with rfl|rest
    · exact up.symmEq b
    exact maximal _ rest a b d
  obtain ⟨z,up,fixed,missing,maximal⟩ := ih closed out
  refine ⟨z,up,fixed,missing,?_⟩; intro w mem a b d
  rcases List.mem_cons.mp mem with rfl|rest
  · exact False.elim (step ⟨a,up.trans b,d⟩)
  exact maximal _ rest a b d

theorem maximal {tests : List (Subset X)} (all : ∀ t, t ∈ tests) (law : Closure f)
    (outside : ¬f s x) : ∃ c, below s c ∧ Maximal f x c := by
  obtain ⟨c,sub,ok,no,top⟩ := extend tests (law.stable s) outside
  exact ⟨c,(law.grows _).trans sub,ok,no,fun u => top u (all u)⟩

theorem equivalent {tests : List (Subset X)} (all : ∀ t, t ∈ tests) (op : Closure f) :
    close r = f ↔ Enough f r := by
  refine ⟨necessary,?_⟩; intro fit; funext s; apply below.symmEq
  · intro x yes; apply byContradiction; intro out
    obtain ⟨c,sub,high⟩ := maximal all op out
    obtain ⟨b,rfl⟩ := fit.2 c ⟨x,high⟩
    have on : r x b := byContradiction high.2.1
    obtain ⟨y,inS,touches⟩ := yes b on
    exact sub y inS touches
  intro x yes b incident; apply byContradiction; intro no
  have sub : below s (column r b) := fun y h edge => no ⟨y,h,edge⟩
  have inside := op.mono sub x yes; rw [fit.1] at inside; exact inside incident

theorem economical {tests : List (Subset X)} (all : ∀ t, t ∈ tests) (op : Closure f) :
    close (fun x (c : {u // Essential f u}) => ¬c.val x) = f := by
  rw [equivalent all op]
  have eq (c : {u // Essential f u}) : column (fun x (b : {u // Essential f u}) => ¬b.val x) c = c.val := by
    funext x; simp [column]
  constructor
  · intro c; rw [eq]; obtain ⟨x,h⟩ := c.property; exact h.1
  exact fun c yes => ⟨⟨c,yes⟩,eq _⟩

end Pinwheel.Collective.Concept
