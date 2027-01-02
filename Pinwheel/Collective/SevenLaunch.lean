import Pinwheel.Collective.SevenRestart

/-! Exactly when does the initial input matter? In a feedback circuit
it can depend on idle pins left by the previous transfer. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {p : Program} {x y : BitVec 2} {h : List (BitVec 2)}

def atLaunch (p : Program) (x : BitVec 2) :=
  match p.fetch 0 with
  | some (.driveWait _ guard) => guard.matches x
  | _ => false

def Independent (p : Program) := ∀ x y, atLaunch p x = atLaunch p y

def Opening (p : Program) (s : State a) :=
  (s.phase = .waiting ∧ s.current.isStream = false ∧ ∀ z, test s z = atLaunch p z) ∨
  (s.phase ≠ .waiting ∧ s.phase ≠ .low ∧ ∀ z, atLaunch p z = false)

theorem opening (a p n) : Opening p (ahead a p n []) := by
  let s := fill (beginAt a p n) 0 0
  have f : s.phase = .fetch := rfl
  have pc : s.pc.toNat = 0 := rfl
  rw [ahead,simpleTick]
  change Opening p (latch s 0 0 (fill (engine p s) 0 0))
  simp only [engine,f,pc]
  unfold Opening atLaunch
  rcases row : p.fetch 0 with _|(_|_|_|_|_)
  case some.driveWait => exact .inl ⟨rfl,rfl,fun _ => rfl⟩
  case some.stream =>
    dsimp only
    split <;> exact .inr ⟨by intro h; contradiction,by intro h; contradiction,fun _ => rfl⟩
  all_goals exact .inr ⟨by intro h; contradiction,by intro h; contradiction,fun _ => rfl⟩

theorem Opening.same {s : State a} (ok : Opening p s) (eq : atLaunch p x = atLaunch p y) :
    tick p s x = tick p s y := by
  apply Seen.tick_eq
  · intro wait
    rcases ok with ⟨_,_,read⟩|⟨ne,_⟩
    · rw [read,read,eq]
    contradiction
  intro _ save
  obtain ⟨on,_,early⟩ := captures_fields (fill s 0 x) save
  rcases ok with ⟨_,off,_⟩|⟨left,right,_⟩
  · exact (Bool.false_ne_true (off.symm.trans on)).elim
  rcases early with h|h
  · exact (right h).elim
  exact (left h).elim

theorem Opening.observes {s : State a} (wait : s.phase = .waiting)
    (guard : s.current.isStream = false) (p x) :
    (tick p s x).phase = .fetch ↔ test s x = true := by
  have on : (fill s 0 x).phase = .waiting := wait
  have off : (fill s 0 x).current.isStream = false := guard
  simp only [tick,clock,engine,on,off,test]
  split
  · simp_all
  split <;> simp_all [State.timeoutFault]

theorem remembers (a p n x y u v) :
    (actual a p n [u,v,x]).phase = (actual a p n [u,v,y]).phase ↔
      atLaunch p x = atLaunch p y := by
  rw [shift,shift,ahead,ahead]
  change (tick p (ahead a p n []) x).phase = (tick p (ahead a p n []) y).phase ↔ _
  constructor
  · intro eq
    rcases opening a p n with ⟨wait,off,read⟩|⟨_,_,never⟩
    · apply Bool.eq_iff_iff.mpr
      rw [← read,← read,← Opening.observes wait off p,← Opening.observes wait off p,eq]
    rw [never,never]
  intro eq
  rw [(opening a p n).same eq]

theorem forget (a n) (eq : atLaunch p x = atLaunch p y) (len : 2 ≤ h.length) :
    actual a p n (h ++ [x]) = actual a p n (h ++ [y]) := by
  induction h
  · contradiction
  rename_i u h ih
  obtain _|⟨v,h⟩ := h
  · contradiction
  cases h
  · change actual a p n [u,v,x] = actual a p n [u,v,y]
    rw [shift,shift]
    exact congrArg (fun s => fill s u v) ((opening a p n).same eq)
  exact congrArg (step p (idle u)) (ih (by simp))

theorem criterion (a p n) :
    Independent p ↔ ∀ x y h, 2 ≤ List.length h →
      actual a p n (h ++ [x]) = actual a p n (h ++ [y]) := by
  constructor
  · exact fun ok x y _ len => forget a n (ok x y) len
  intro same x y
  apply (remembers a p n x y 0 0).mp
  exact congrArg State.phase (same x y [0,0] (by decide))

theorem Free.pins {s : State a} (ok : Free s) (n) (eq : atLaunch p x = atLaunch p y) (h) :
    (resume p s n (h ++ [x])).pins = (actual a p n (h ++ [y])).pins := by
  cases h
  · rw [List.nil_append,List.nil_append,ok.first]
    rfl
  rename_i u h
  rw [ok.again p n (by simp)]
  cases h
  · simp only [List.cons_append,List.nil_append,shift]
    rfl
  rw [forget a n eq (by simp)]
  rfl

end Pinwheel.Collective.Seven.Machine
