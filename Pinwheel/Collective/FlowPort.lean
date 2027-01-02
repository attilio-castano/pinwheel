import Pinwheel.Collective.FlowBand

/-! One public time, independent programs. Factor the universal placement test. -/
namespace Pinwheel.Collective.Flow.Share

open Duplex Level

variable {X Y : Type} {u : X → Row} {v : Y → Row}
    {p q r : Port} {k : Bool}

structure Row where
  voted : Bool
  ok : Level → Prop

/-- What a local program needs from a shared signal when it did not vote. -/
def Row.safe (r : Row) (external marker : Bool) :=
  r.voted = false → r.ok (signal external marker)

structure Port where
  may : Prop
  silent : Prop
  allow : Level → Prop

def expose (u : X → Row) : Port :=
  ⟨∃ x, (u x).voted = true, ∃ x, (u x).voted = false,
   fun z => ∀ x, (u x).voted = false → (u x).ok z⟩

def Port.receives (p q : Port) (k : Bool) :=
  (q.may → p.allow answer) ∧ (q.silent → p.allow (signal false k))

def Fits (p q : Port) (k : Bool) := p.receives q k ∧ q.receives p k

def Compatible (p q : Port) := ∃ k, Fits p q k

theorem receive : (expose u).receives (expose v) k ↔
    ∀ x y, (u x).safe (v y).voted k := by
  unfold Port.receives expose Row.safe
  simp only
  constructor
  · intro h x y he; cases e : (v y).voted
    · exact h.2 ⟨y,e⟩ x he
    exact h.1 ⟨y,e⟩ x he
  intro h
  constructor <;> rintro ⟨y,e⟩ x he <;>
    simpa only [e,signal,ite_true,Bool.false_eq_true,ite_false] using h x y he

theorem fits : Fits (expose u) (expose v) k ↔
    ∀ x y, (u x).safe (v y).voted k ∧ (v y).safe (u x).voted k := by
  rw [Fits,receive,receive]
  grind

def together (a b : Row) : Row :=
  ⟨a.voted || b.voted, fun z => a.ok z ∧ b.ok z⟩

def parallel (p q : Port) : Port :=
  ⟨p.may ∨ q.may, p.silent ∧ q.silent,
   fun z => p.silent → q.silent → p.allow z ∧ q.allow z⟩

def Port.Good (p : Port) :=
  (p.may ∨ p.silent) ∧ (¬p.silent → ∀ z, p.allow z) ∧ ∃ k, p.allow (signal false k)

theorem good [Nonempty X] (h : ∀ x, (u x).safe false k) : (expose u).Good := by
  obtain ⟨a⟩ := ‹Nonempty X›
  refine ⟨?_,?_,k,h⟩
  · cases e : (u a).voted
    · exact .inr ⟨a,e⟩
    exact .inl ⟨a,e⟩
  exact fun n _ x e => False.elim (n ⟨x,e⟩)

theorem port_eq {p q : Port} (a : p.may ↔ q.may) (b : p.silent ↔ q.silent)
    (c : ∀ z, p.allow z ↔ q.allow z) : p = q := by
  cases p; cases q
  simp only at a b c
  congr <;> first | apply propext; assumption | exact funext fun z => propext (c z)

theorem parallel_eq [Nonempty X] [Nonempty Y] :
    expose (fun xy : X × Y => together (u xy.1) (v xy.2)) = parallel (expose u) (expose v) := by
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨b⟩ := ‹Nonempty Y›
  apply port_eq <;> simp [parallel,expose,together] <;> grind

theorem commute : parallel p q = parallel q p := by
  apply port_eq <;> simp [parallel] <;> grind

theorem associative : parallel (parallel p q) r = parallel p (parallel q r) := by
  apply port_eq <;> simp [parallel] <;> grind

theorem Fits.flip (h : Fits p q k) : Fits q p k := by
  exact h.symm

theorem Fits.combine (h : Fits p q k) (a : p.Good) (b : q.Good) : (parallel p q).Good := by
  unfold Port.Good parallel
  simp only
  refine ⟨?_,?_,k,?_⟩
  · grind [Port.Good]
  · grind
  exact fun x y => ⟨h.1.2 y,h.2.2 x⟩

theorem common (a : p.Good) (b : q.Good) : Compatible p q ↔
    (p.may → q.allow answer) ∧ (q.may → p.allow answer) ∧
    ∃ k, p.allow (signal false k) ∧ q.allow (signal false k) := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨h.2.1,h.1.1,?_⟩
    by_cases hp : p.silent <;> by_cases hq : q.silent
    · exact ⟨k,h.1.2 hq,h.2.2 hp⟩
    · exact a.2.2.imp fun j hj => ⟨hj,b.2.1 hq _⟩
    all_goals exact b.2.2.imp fun j hj => ⟨a.2.1 hp _,hj⟩
  rintro ⟨h,l,k,u,v⟩
  exact ⟨k,⟨l,fun _ => u⟩,h,fun _ => v⟩

end Pinwheel.Collective.Flow.Share
