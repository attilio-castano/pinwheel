import Pinwheel.Collective.SevenControl

/-! The normal-return obstruction applies to the actual
sampled-ready program semantics. Seven identical quiet hosts
after launch, possibly seven different images and counts. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady
open Record (Voter Net Log)
open Record.Net (Gate control bits view)

variable {a : Nat} {W : Type}
  {g h : Log W} {s r : Record.State W}

/-- An installed program and START count per voter per proposal.
Grant arbitrary decoding of *all* stable state including private
fields. Even the meaning of the output pins may be programmed.
Only the physical taps and possible sink connections stay fixed. -/
structure Setup (a : Nat) (W : Type) where
  image : Voter → Bool → Program
  count : Voter → Bool → BitVec 16
  tap : Voter → Fin 2 → W
  writes : Voter → W → Prop
  pull : Voter → Bool → Pins → Record.State W
  decode : Voter → Bool → State a → Bool

namespace Setup

variable (d : Setup a W) (i : Voter) (b : Bool) {n : Nat}

def port : Port a W := ⟨d.image i b, d.count i b, d.tap i⟩

def net : Net W where
  writes := d.writes
  send i b h := d.pull i b ((d.port i b).run h).pins
  read i b h := d.decode i b (fill ((d.port i b).run h) 0 0)

/-- By this deadline every honest device has returned normally.
Includes the fault copying honest behavior. -/
def Completes (n : Nat) :=
  ∀ i b h, d.net.live n i b h → ((d.port i b).run h).phase = .completed

theorem taps :
    let c := d.port i false
    let e := d.port i true
    (c.data = e.data ∧ c.aux = e.aux) ∨ (c.data = e.aux ∧ c.aux = e.data) := by
  simp only [Port.data,Port.aux,port]
  have both (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  rcases both (lane (d.image i true)) with a|a <;>
    rcases both (lane (d.image i false)) with c|c <;> simp [a,c,flip]

theorem localView :
    d.net.Local i b (d.port i b).data (d.port i b).aux := by
  have eq (g h) (v : view (d.port i b).data (d.port i b).aux g =
      view (d.port i b).data (d.port i b).aux h) :
      (d.port i b).run g = (d.port i b).run h := by
    unfold Port.run
    rw [(d.port i b).history v]
  constructor <;> intro g h v <;> simp only [net,eq g h v]

theorem capture :
    let c := d.port i b
    d.net.Detached i b c.data c.aux c.save ∨
    ∃ value, ∀ h s, c.save h s = true → s c.data = value := by
  let c := d.port i b
  by_cases off : Open c.program
  · left
    intro g h same
    have eq : c.Same g h := same
    exact ⟨congrArg (d.pull i b) (eq.pins off), fun _ _ v => eq.next off v⟩
  exact Or.inr (c.fixed off)

theorem saved (doneBy : d.Completes n) :
    d.net.Saved n i b (d.port i b).data (d.port i b).save := by
  let c := d.port i b
  let x := Record.Net.uniform b
  obtain ⟨j,good⟩ := (show ∀ i : Voter, ∃ j, i ≠ j by decide +kernel) i
  let h := d.net.run x (fun _ => False) n
  have live : d.net.live n i b h :=
    ⟨Record.Net.run_length ..,j,x,good,rfl,d.net.run_ok x n (fun _ e => e.elim)⟩
  refine ⟨(bits c.save c.data h).length,?_,?_⟩
  · exact fun g a => (c.compare (doneBy i b g a) (doneBy i b h live)).1
  intro g k l r same
  exact congrArg (d.decode i b) ((c.compare (doneBy i b g l) (doneBy i b k r)).2 same)

/-- A stable local answer and a guarantee of ordinary completion
cannot both be provided by these seven quiet programs. -/
theorem impossible (doneBy : d.Completes n) : ¬d.net.Works n := by
  exact Record.Net.Normal.impossible (u:=fun i b => (d.port i b).data)
    (v:=fun i b => (d.port i b).aux) (f:=fun i b => (d.port i b).save)
    ⟨d.taps, fun i b => d.saved i b doneBy,d.localView,d.capture⟩

end Setup

end Pinwheel.Collective.Seven.Machine
