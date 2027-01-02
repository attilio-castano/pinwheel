import Pinwheel.Collective.InhibitSequence

/-! Uniform credits chosen without computing any of the answers. -/
namespace Pinwheel.Collective.Inhibit

open Program.StreamingReady Pipeline Cycle Sink

variable {ι : Type} {a t n j : Nat}
  {b : Board a ι} {g : Group ι} {s : States ι} {u : Command ι} {i : ι}
  {r d : Counter ι} {w v : List (Command ι)}

def reset : Command ι := ⟨false,false,fun _ => true,fun _ => false⟩
def initial : States ι := fun _ => .live

def active (w : List (Command ι)) := w.countP Command.data

def fixed (n : Nat) : Counter ι := fun _ => n+1

def reserve (n : Nat) (used : Counter ι) : Counter ι := fun i => n-used i+1

theorem quiet (g : Group ι) (s : States ι) (u : Command ι) (off : u.data = false) :
    next g u s = initial ∧ yes g u s = false ∧ present g u s = false := by
  have no : present g u s = false := by simp [present,listens,off]
  simp [funext_iff,next,update,no,initial,yes,listens,off]

theorem ends (g : Group ι) (s : States ι) (w : List (Command ι)) :
    (play g s (w++[reset])).finish = initial := by
  rw [concat]
  exact (quiet g _ reset rfl).1

theorem price (g : Group ι) (s : States ι) (w : List (Command ι)) (i : ι) :
    (play g s w).relayHits i ≤ active w ∧ (play g s w).detectorHits i ≤ active w := by
  induction w generalizing s
  · simp [play]
  rename_i u w ih
  have e := ih (next g u s)
  simp only [play,creditR,creditD,listens,active,List.countP_cons]
  unfold active at e
  cases a : u.data
  · rw [(quiet g s u a).1]
    simpa [initial,muted,(quiet g s u a).1] using e
  · have x := Bool.toNat_le (!muted (s i))
    have y := Bool.toNat_le (muted (next g u s i))
    simp
    omega

theorem exactCredit {x : Counter ι} (le : ∀ i, x i ≤ n) :
    plus x (reserve n x) = fixed n := by
  funext i
  unfold plus reserve fixed
  have := le i
  omega

theorem uniform (z : connect b g t w) (warm : Ready b g t s (fixed (active w)) (fixed (active w))) :
    let x := play g s w
    Ready b g (t+12*w.length) x.finish
      (reserve (active w) x.relayHits) (reserve (active w) x.detectorHits) ∧
    watch b g s t w ∧ observed b g t w.length = x.words := by
  have R := exactCredit (fun i => (price g s w i).1)
  have D := exactCredit (fun i => (price g s w i).2)
  obtain ⟨go,trace⟩ := perform (s:=s) (r:=reserve (active w) (play g s w).relayHits)
    (d:=reserve (active w) (play g s w).detectorHits) z (by rw [R,D]; exact warm)
    (fun _ _ => Nat.succ_pos _) (fun _ _ => Nat.succ_pos _)
  exact ⟨go,trace,observes trace⟩

end Pinwheel.Collective.Inhibit
