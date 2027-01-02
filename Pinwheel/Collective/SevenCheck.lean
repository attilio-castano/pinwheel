import Pinwheel.Collective.SevenHandoff

/-! Compact edit checks. Compare an assembled image and a
recorded status with the independent calculation. A finite check
of the summary suffices for every off-contact fault waveform. -/
namespace Pinwheel.Collective.Seven.Forward

open Program.StreamingReady

def layout (pulse park : Nat) : Plan := fun i =>
  if pulse.testBit i.val then .pulse else if park.testBit i.val then .idle else .release

def ballot (fault : Participant) (mask : Nat) (a b : Bool) : Trial :=
  ⟨fault,fun i => mask.testBit i.val,a,b⟩

def parts (f : Plan) (q : Trial) := (List.finRange 7).map (pins f q) ++ [.listener]

def loads (f : Plan) (q : Trial) := (parts f q).map fun p =>
  [p.image.idle.levels.toNat,p.image.idle.enabled.toNat,p.count.toNat] ++ p.words.map BitVec.toNat

def observe (f : Plan) (q : Trial) :=
  ((List.finRange 7).filter fun i => i != q.fault).map (pins f q) ++ [.listener]

def predicted (f : Plan) (q : Trial) := (observe f q).map fun p =>
  (p.answer (first q) (second f q),p.doneAt (first q) (second f q))

def records (f : Plan) (q : Trial) (other : Nat → Bool) (t : Nat) :=
  (observe f q).map fun p => final f q other t p

def window (f : Plan) (q : Trial) :=
  (lineAt q.fault q.first q.vote, lineAt q.fault q.second (echo f q))

theorem retained (f q other) {t : Nat} (late : 36 ≤ t) :
    records f q other t = (predicted f q).map (fun r => status r.1) := by
  unfold records predicted
  rw [List.map_map]
  apply congrArg (fun g : Part → Phase => List.map g (observe f q))
  funext p
  exact deadline _ _ _ late _

theorem phases (f q other) {t : Nat} (on : 2 ≤ t) :
    (observe f q).map (fun p => (final f q other t p).busy) =
      (predicted f q).map (fun r => decide (t < r.2)) := by
  unfold predicted
  rw [List.map_map]
  apply congrArg (fun g : Part → Bool => List.map g (observe f q))
  funext p
  have eq := ((inputs f q other t).prediction p (by rw [size]; exact on)).2
  rw [size] at eq
  change (final f q other t p).busy = decide (t < p.doneAt (first q) (second f q))
  split at eq
  · rename_i e
    rw [decide_eq_true e]
    exact eq
  rename_i e
  rw [decide_eq_false e,final,eq]
  cases p.answer (first q) (second f q) <;> rfl

theorem contacts (f q other) :
    let sampled := fun t => lineAt q.fault (action q other t) (drive f q (run f q other t))
    (sampled 9,sampled 20) = window f q := by
  dsimp only
  rw [(sources (inputs f q other 9)).1 rfl,(sources (inputs f q other 20)).2 rfl]
  rfl

end Pinwheel.Collective.Seven.Forward
