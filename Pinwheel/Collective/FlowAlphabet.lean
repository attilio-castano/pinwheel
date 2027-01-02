import Pinwheel.Collective.FlowParallel

/-! All the interfaces for a prescribed marker. Four local tests recover them. -/
namespace Pinwheel.Collective.Flow.Share

open Level

variable {p q r : Port}

/-- The admissible levels on silence, in increasing order. -/
inductive Window where
  | off | noVote | any | mark | held
  deriving DecidableEq, Repr

def Window.admits : Window → Level → Prop
  | .off => fun t => t = absent
  | .noVote => fun t => t ≠ answer
  | .any => fun _ => True
  | .mark => fun t => t = renew
  | .held => fun t => t ≠ absent

inductive Code where
  | unforced (may : Bool) (window : Window)
  | forced
  deriving DecidableEq, Repr

def Code.port : Code → Port
  | .unforced v b => ⟨v,True,b.admits⟩
  | .forced => ⟨True,False,fun _ => True⟩

def noVote := Code.port (.unforced false .noVote)
def offOnly := Code.port (.unforced false .off)
def held := Code.port (.unforced false .held)
def certain := Code.port .forced

theorem Code.sound (c : Code) : Sound c.port := by
  cases c
  · rename_i v b; cases b <;>
    simp [port,Sound,Port.Good,Interval,Window.admits,signal,Bool.exists_bool]
  simp [port,Sound,Port.Good,Interval]

theorem window (a : Sound p) : ∃ w, ∀ t, p.allow t ↔ Window.admits w t := by
  obtain ⟨k,h⟩ := a.1.2.2
  have e := a.2
  by_cases i : p.allow absent
  · by_cases j : p.allow answer
    · exact ⟨.any,fun t => by cases t <;> simp [Window.admits,i,j,e i j]⟩
    by_cases l : p.allow renew
    · exact ⟨.noVote,fun t => by cases t <;> simp [Window.admits,i,j,l]⟩
    exact ⟨.off,fun t => by cases t <;> simp [Window.admits,i,j,l]⟩
  have h' : p.allow renew := by cases k; contradiction; exact h
  by_cases j : p.allow answer
  · exact ⟨.held,fun t => by cases t <;> simp [Window.admits,i,j,h']⟩
  exact ⟨.mark,fun t => by cases t <;> simp [Window.admits,i,j,h']⟩

theorem encode (a : Sound p) : ∃ c : Code, p = c.port := by
  by_cases h : p.silent
  · obtain ⟨w,e⟩ := window a
    by_cases v : p.may
    · exact ⟨.unforced true w,port_eq (by simp [v,Code.port]) (by simp [h,Code.port]) e⟩
    exact ⟨.unforced false w,port_eq (by simp [v,Code.port]) (by simp [h,Code.port]) e⟩
  have v := a.1.1.resolve_right h
  exact ⟨.forced,port_eq (by simp [v,Code.port]) (by simp [h,Code.port])
  (fun t => by simp [Code.port,a.1.2.1 h t])⟩

theorem Code.unique {a b : Code} (h : a.port = b.port) : a = b := by
  have v := congrArg Port.may h
  have s := congrArg Port.silent h
  have z := congrArg (fun p => p.allow absent) h
  have m := congrArg (fun p => p.allow renew) h
  have r := congrArg (fun p => p.allow answer) h
  cases a <;> cases b <;> simp [port] at *
  rename_i i x j y
  cases x <;> cases y <;> simp_all [Window.admits] <;> grind

theorem fits_unit {k : Bool} : Fits p unit k ↔ p.allow (signal false k) := by
  simp [Fits,Port.receives,unit]

theorem fits_noVote : Fits p noVote false ↔ ¬p.may ∧ p.allow absent := by
  simp [Fits,noVote,Port.receives,Code.port,Window.admits,signal,and_comm]

theorem fits_held (a : Sound p) : Fits p held false ↔ ¬p.silent := by
  simp [Fits,held,Port.receives,Code.port,Window.admits,signal]
  exact fun h => a.1.2.1 h _

theorem fits_certain : Fits p certain false ↔ p.allow answer := by
  simp [Fits,certain,Port.receives,Code.port]

theorem fits_may (a : Sound p) : (∃ k, Fits p noVote k) ↔ ¬p.may := by
  obtain ⟨i,h⟩ := a.1.2.2
  simp [Fits,noVote,Port.receives,Code.port,Window.admits]
  cases i <;> simp [signal] at * <;> grind

theorem precise (a : Sound p) (b : Sound q) :
    (∀ r, Sound r → ∀ k, Fits p r k ↔ Fits q r k) ↔ p = q := by
  constructor
  · intro h
    apply port_eq
    · have z := h noVote (Code.sound _)
      have i := fits_may a
      have j := fits_may b
      grind
    · have z := h held (Code.sound _) false
      rw [fits_held a,fits_held b] at z
      grind
    intro t
    cases t
    · simpa [fits_unit,signal] using h unit unit_sound false
    · simpa [fits_unit,signal] using h unit unit_sound true
    simpa only [fits_certain] using h certain (Code.sound _) false
  rintro rfl r _ k; rfl

end Pinwheel.Collective.Flow.Share
