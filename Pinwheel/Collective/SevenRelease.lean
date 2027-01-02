import Pinwheel.Collective.SevenReturn

/-! Even an observer of both live sampler stages cannot
recover a persistent answer after a releasing return. The fault
is allowed to release too. Two more clocks suffice. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady
open Record (Voter Net Log)
open Record.Net (Gate control bits view)

variable {a : Nat} {W : Type}
  {g h : Log W} {s r : Record.State W}

def released (W : Type) : Record.State W := fun _ => false

/-- Changing only the reader does not change admissible executions. -/
theorem exchange {p q : Net W} (actions : p.send = q.send) (wire : p.writes = q.writes)
    {x : Record.Votes} {j : Voter} (ok : p.Allows x j h) : q.Allows x j h := by
  induction ok
  · exact .start
  rename_i edge ih
  exact ih.next (by simpa only [Record.Net.Step,Record.Net.Low,actions,wire] using edge)

theorem Port.more (c : Port a W) (doneBy : (c.run h).phase = .completed) :
    c.run (released W :: h) = fill (c.run h) 3 (c.run h).samplerFirst := by
  unfold Port.run at *
  rw [List.map_cons,stopped doneBy]
  rw [show c.raw (released W) = 3 by
    change BitVec.ofBool true ++ BitVec.ofBool true = 3#2
    decide +kernel]

theorem Port.clear (c : Port a W) (doneBy : (c.run h).phase = .completed) :
    c.run (released W :: released W :: h) = fill (c.run h) 3 3 := by
  rw [c.more (h:=released W :: h) (by rw [c.more doneBy]; exact doneBy),c.more doneBy]
  rfl

namespace Setup

variable (d : Setup a W) {n : Nat} {x : Record.Votes} {j : Voter}

def listen : Net W :=
  {d.net with read := fun i b h => d.decode i b ((d.port i b).run h)}

def after : Setup a W :=
  {d with decode := fun i b s => d.decode i b (fill s 3 3)}

def Releases (n : Nat) :=
  ∀ i b h, d.net.live n i b h → ∀ w, d.writes i w → d.net.send i b h w = false

theorem after_done (ok : d.Completes n) : d.after.Completes n := by
  rintro i b h ⟨size,j,x,good,vote,valid⟩
  exact ok i b h ⟨size,j,x,good,vote,exchange (p:=d.after.net) (q:=d.net) rfl rfl valid⟩

theorem extension (ok : d.Completes n) (off : d.Releases n)
    (yes : d.after.net.Allows x j h) (size : h.length = n) :
    d.listen.Allows x j (released W :: released W :: h) ∧
    ∀ i, i ≠ j → d.listen.read i (x i) (released W :: released W :: h) =
      d.after.net.read i (x i) h := by
  have live (i) (good : i ≠ j) : d.net.live n i (x i) h :=
    ⟨size,j,x,good,rfl,exchange (p:=d.after.net) (q:=d.net) rfl rfl yes⟩
  have base : d.listen.Allows x j h := exchange (p:=d.after.net) (q:=d.listen) rfl rfl yes
  have free (i) (good : i ≠ j) w := off i _ _ (live i good) w
  constructor
  · apply Record.Net.Allows.next (Record.Net.Allows.next base _)
    · intro w
      refine ⟨?_,fun bad => by contradiction⟩
      rintro ⟨i,honest,wire,drive⟩
      change d.pull i (x i) ((d.port i (x i)).run (released W :: h)).pins w = true at drive
      rw [Port.more _ (ok i _ _ (live i honest))] at drive
      exact False.elim <| Bool.false_ne_true ((free i honest w wire).symm.trans drive)
    intro w
    refine ⟨?_,fun bad => by contradiction⟩
    rintro ⟨i,honest,wire,drive⟩
    exact False.elim <| Bool.false_ne_true ((free i honest w wire).symm.trans drive)
  intro i good
  exact congrArg (d.decode i (x i)) ((d.port i (x i)).clear (ok _ _ _ (live i good)))

theorem unstable (ok : d.Completes n) (off : d.Releases n) :
    ¬d.listen.Works (n+2) := by
  intro later
  apply d.after.impossible (d.after_done ok)
  constructor
  · intro x j h yes size i k good also
    obtain ⟨valid,same⟩ := d.extension ok off yes size
    rw [←same i good,←same k also]
    exact later.agree _ _ _ valid (by simp [size]) i k good also
  intro x j h yes size b votes i good
  obtain ⟨valid,same⟩ := d.extension ok off yes size
  rw [←same i good]
  exact later.valid _ _ _ valid (by simp [size]) b votes i good

end Setup

end Pinwheel.Collective.Seven.Machine
