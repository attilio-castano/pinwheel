import Pinwheel.Collective.FlowPrelude

/-! Each side can ask for any of the eleven interfaces, independently of the other side. -/
namespace Pinwheel.Collective.Flow.Share

open Duplex Level

variable {a b : Code} {late fine : Bool}

variable {w : Window} {j m : Bool} {z : Level}

theorem measure_a : ((contact w false ⟨false,j⟩ ⟨w.keep,m⟩).left fine).ok z ↔
    w.admits z := by
  simp only [Event.left,Event.stay,contact,Bool.forall_bool]
  cases w <;> simp only [Window.admits] <;> cases z <;> cases j <;>
    cases m <;> cases fine <;> decide +kernel

theorem measure_b : ((contact w true ⟨j,false⟩ ⟨m,w.keep⟩).right fine).ok z ↔
    w.admits z := by
  simp only [Event.right,Event.stay,contact,Bool.forall_bool]
  cases w <;> simp only [Window.admits] <;> cases z <;> cases j <;>
    cases m <;> cases fine <;> decide +kernel

theorem ignore_a : ((contact w true ⟨false,j⟩ ⟨m,w.keep⟩).left fine).ok z := by
  simp only [Event.left,Event.stay,contact,Bool.forall_bool]
  cases w <;> cases z <;> cases j <;> cases m <;> cases fine <;> decide +kernel

theorem ignore_b : ((contact w false ⟨j,false⟩ ⟨w.keep,m⟩).right fine).ok z := by
  simp only [Event.right,Event.stay,contact,Bool.forall_bool]
  cases w <;> cases z <;> cases j <;> cases m <;> cases fine <;> decide +kernel

def leftPort (fine : Bool) (a b : Code) := expose fun i => (trial a b i).left fine
def rightPort (fine : Bool) (a b : Code) := expose fun i => (trial a b i).right fine

theorem label_a {f c : Pair} :
    ((contact w late f c).left fine).voted = f.left := rfl

theorem label_b {f c : Pair} :
    ((contact w late f c).right fine).voted = f.right := rfl

theorem exhibit_a : leftPort fine a b = a.port := by
  apply port_eq
  · cases a <;> simp [leftPort,expose,Event.left,trial_votes,Code.port,Code.must,Code.can]
  · cases a <;> simp [leftPort,expose,Event.left,trial_votes,Code.port,Code.must,Code.can]
  intro z
  simp only [leftPort,expose,Bool.forall_bool,trial_eq]
  cases a
  · rename_i v w; cases v <;>
    simp [label_a,Code.window,Code.can,Code.must,Code.port,measure_a,ignore_a]
  simp [label_a,Code.can,Code.must,Code.port]

theorem exhibit_b : rightPort fine a b = b.port := by
  apply port_eq
  · cases b <;> simp [rightPort,expose,Event.right,trial_votes,Code.port,Code.must,Code.can]
  · cases b <;> simp [rightPort,expose,Event.right,trial_votes,Code.port,Code.must,Code.can]
  intro z
  simp only [rightPort,expose,Bool.forall_bool,trial_eq]
  cases b
  · rename_i v w; cases v <;>
    simp [label_b,Code.window,Code.can,Code.must,Code.port,measure_b,ignore_b]
  simp [label_b,Code.can,Code.must,Code.port]

theorem complete (fine : Bool) (p q : Port) (x : Sound p) (y : Sound q) :
    ∃ a b : Code, leftPort fine a b = p ∧ rightPort fine a b = q :=
  (encode x).elim fun a u => (encode y).elim fun b v =>
    ⟨a,b,exhibit_a.trans u.symm,exhibit_b.trans v.symm⟩

end Pinwheel.Collective.Flow.Share
