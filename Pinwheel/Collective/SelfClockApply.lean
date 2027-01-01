import Pinwheel.Collective.SelfClockWire

/-! Lifting a common sequence of raw masks to a table on live phases. -/
namespace Pinwheel.Collective.SelfClock

open Program.StreamingReady Pipeline Cycle Sink

variable {K W i j a b n r t s f k x y z : Nat} {d : Profile}
  {p : Program} {h : Execution a p} {u v q : Option Nat} {c : Frame} {w l : List Frame}

def Bus (K W : Nat) (d : Profile) (h : Execution a p) (f : Nat) : List Frame → Prop
  | [] => True
  | c::cs => Wire K W d h f c ∧ Bus K W d h (f+d.stride) cs

theorem Wire.search (line : Wire K W d h f c) (credit : 0 < n) (le : i ≤ K)
    (on : On d h (f+i*W) idle (n+1)) :
    End d h f W (seek K c i) n := by
  generalize eq : K-i = j
  induction j generalizing i
  · rw [show i=K by omega,line.size] at on
    rw [noMore (by omega : K ≤ i)]
    exact on
  · rename_i j ih
    have hi : i < K := by omega
    cases e : forced c i
    · rw [pass e]
      exact ih hi (line.clear hi on e) (by omega)
    · rw [located hi e]
      exact line.fire hi credit on rfl ((line.idleRead hi on).trans e)

theorem Wire.apply (line : Wire K W d h f c) (credit : 0 < n) (ok : valid K q)
    (on : On d h f (phase d W q) (n+1)) : End d h f W (step K c q) n := by
  cases q
  · exact line.search credit (Nat.zero_le _) (by simpa [phase] using on)
  · rename_i i
    change i < K at ok
    have a := on.coast (i:=i*W) (Nat.le_refl _) (.inl (by omega))
    rw [Nat.sub_self] at a
    simp only [step]
    cases e : c.gate i
    · exact line.search credit ok (line.shut ok a e)
    · exact line.fire ok credit a rfl ((line.own ok a).trans e)

theorem Bus.run_word (bus : Bus K W d h f w) (credit : 0 < n) (ok : valid K q)
    (on : On d h f (phase d W q) (n+w.length)) :
    On d h (f+w.length*d.stride) (phase d W (run K q w).1) (n+(run K q w).2) := by
  induction w generalizing q f n
  · simpa [run] using on
  · rename_i c w ih
    obtain ⟨line,rest⟩ := bus
    have a := line.apply (n:=n+w.length) (by omega) ok
      (by rw [List.length_cons,← Nat.add_assoc] at on; exact on)
    unfold End at a
    rw [show n+w.length+skip (step K c q) = n+skip (step K c q)+w.length by omega] at a
    have b := ih rest (by omega : 0 < n+skip (step K c q)) (valid_step ok) a
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (w.length*d.stride),← Nat.add_assoc]
    simpa only [run,Nat.add_assoc] using b

theorem Maps.realize (m : Maps K w i j r) (bus : Bus K W d h f w) (credit : 0 < n)
    (ok : i < K) (on : On d h f (arc d (i*W)) (n+w.length)) :
    On d h (f+w.length*d.stride) (arc d (j*W)) (n+r) := by
  have u := bus.run_word credit (q:=some i) ok on
  unfold Maps Leads at m
  rw [m] at u
  exact u

end Pinwheel.Collective.SelfClock
