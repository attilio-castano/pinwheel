import Pinwheel.Collective.FlowAlphabet

/-! The smaller interface when the compiler chooses the marker. -/
namespace Pinwheel.Collective.Flow.Share

open Level

variable {p q r : Port}

structure Key where
  may : Prop
  vote : Prop
  mark : Prop
  low : Prop

/-- A possible speaker need only answer the absence question if it
cannot use a marker. In that case it necessarily tolerates absence. -/
def code (p : Port) : Key :=
  ⟨p.may,p.allow answer,p.allow renew,p.may ∨ p.allow absent⟩

def Accept (u v : Key) :=
  (u.may → v.vote) ∧ (v.may → u.vote) ∧
  ((u.mark ∧ v.mark) ∨ (u.low ∧ v.low))

def combineKeys (u v : Key) : Key :=
  ⟨u.may ∨ v.may,u.vote ∧ v.vote,u.mark ∧ v.mark,
    u.may ∨ v.may ∨ (u.low ∧ v.low)⟩

theorem either (a : Sound p) : p.allow absent ∨ p.allow renew := by
  obtain ⟨k,h⟩ := a.1.2.2
  cases k
  · exact .inl h
  exact .inr h

theorem choose (a : Sound p) (b : Sound q) :
    Compatible p q ↔ Accept (code p) (code q) := by
  rw [common a.1 b.1]
  have x := can_renew a
  have y := can_renew b
  have u := either a
  have v := either b
  simp [Accept,code,Bool.exists_bool,signal]
  grind

theorem prefer (a : Sound p) (b : Sound q) (h : Accept (code p) (code q)) :
    Fits p q true ∧ (code p).mark ∧ (code q).mark ∨
    Fits p q false ∧ ¬((code p).mark ∧ (code q).mark) := by
  have y := (common a.1 b.1).mp ((choose a b).mpr h)
  simp [code,Fits,Port.receives,Bool.exists_bool,signal] at y ⊢
  grind

theorem composeKey (a : Sound p) (b : Sound q) (h : Compatible p q) :
    code (parallel p q) = combineKeys (code p) (code q) := by
  obtain ⟨i,j,l⟩ := (common a.1 b.1).mp h
  have x := can_renew a
  have y := can_renew b
  simp [code,parallel,combineKeys]
  grind [Sound,Port.Good]

theorem compulsory (a : Sound p) : Compatible p certain ↔ p.allow answer := by
  rw [common (q:=certain) a.1 (Code.sound _).1]
  simp [certain,Code.port]
  have v := either a
  simp [signal]
  grind

theorem test_low (a : Sound p) : Compatible p offOnly ↔ ¬p.may ∧ p.allow absent := by
  rw [common (q:=offOnly) a.1 (Code.sound _).1]
  simp [offOnly,Code.port,Window.admits,signal]

theorem test_renew (a : Sound p) : Compatible p held ↔ p.allow renew := by
  rw [common (q:=held) a.1 (Code.sound _).1]
  simp [held,Code.port,Window.admits,signal]

theorem identify (a : Sound p) (b : Sound q) :
    (∀ r, Sound r → (Compatible p r ↔ Compatible q r)) ↔ code p = code q := by
  constructor
  · intro h
    have v := h noVote (Code.sound _)
    have x := h certain (Code.sound _)
    have y := h held (Code.sound _)
    have z := h offOnly (Code.sound _)
    rw [Compatible,Compatible,fits_may a,fits_may b] at v
    rw [compulsory a,compulsory b] at x
    rw [test_renew a,test_renew b] at y
    rw [test_low a,test_low b] at z
    simp [code]
    grind
  intro e r c
  rw [choose a c,choose b c,e]

/-- Five possibilities with no offers and three with possible offers. -/
inductive Letter where
  | passive (w : Window)
  | activeOff | activeNoVote | activeAny
  deriving DecidableEq, Repr

def Letter.full : Letter → Code
  | .passive w => .unforced false w
  | .activeOff => .unforced true .off
  | .activeNoVote => .unforced true .noVote
  | .activeAny => .unforced true .any

def Code.short : Code → Letter
  | .unforced false w => .passive w
  | .unforced true .off => .activeOff
  | .unforced true .noVote | .unforced true .mark => .activeNoVote
  | _ => .activeAny

theorem compress (c : Code) : code c.port = code c.short.full.port := by
  cases c
  · rename_i v w; cases v <;> cases w <;>
    simp [Code.short,Letter.full,code,Code.port,Window.admits]
  simp [Code.short,Letter.full,code,Code.port,Window.admits]

theorem letters {u v : Letter} (h : code u.full.port = code v.full.port) : u = v := by
  cases u <;> cases v <;> simp [code,Letter.full,Code.port,Window.admits] at h ⊢
  rename_i x y
  cases x <;> cases y <;> simp_all

theorem eight (a : Sound p) :
    ∃ u : Letter,
      (∀ r, Sound r → (Compatible p r ↔ Compatible u.full.port r)) ∧
      ∀ v : Letter, (∀ r, Sound r → (Compatible p r ↔ Compatible v.full.port r)) → v = u := by
  obtain ⟨c,rfl⟩ := encode a
  refine ⟨c.short,(identify a (Code.sound _)).mpr (compress _),?_⟩
  intro v h
  exact letters (((identify a (Code.sound _)).mp h).symm.trans (compress _))

end Pinwheel.Collective.Flow.Share
