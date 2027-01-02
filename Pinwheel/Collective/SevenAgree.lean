import Pinwheel.Collective.SevenSuccess

/-! Match the steps of any two normal returns. Even
their internal states, except the live sampler stages, are the
same if the received bits match. Their widths always agree. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {p : Program} {s r : State a}
  {x y z : BitVec 2} {g h : List (BitVec 2)}

variable {l m : List Bool} {q t : State a} {count : BitVec 16}

structure Match (s r : State a) (x y : BitVec 2) : Prop where
  before : blank s = blank r
  left : s.phase = .waiting → test s x = true
  right : r.phase = .waiting → test r y = true

theorem Match.ready (e : Match s r x y) : Seen (blank s) x y := by
  intro w
  have z : test (blank r) y = true := e.right ((congrArg State.phase e.before).symm.trans w)
  rw [← e.before] at z
  exact (e.left w).trans z.symm

theorem Match.advance (e : Match s r x y) (p : Program) :
    blank (trim (tick p s x)) = blank (trim (tick p r y)) := by
  have t := e.ready.control p
  rw [tick_blank,e.before,tick_blank] at t
  exact congrArg trim t

theorem Match.same (e : Match s r x y) : gate s x = gate r y := by
  have t := e.ready.gates
  change gate s x = gate (blank s) y at t
  rw [e.before] at t
  exact t

theorem Match.cut (e : Match s r x y)
    (eq : event s x ++ l = event r y ++ m) :
    l = m ∧ Data s x y false := by
  have hit := e.same
  unfold event State.rxEvent at eq
  change (fill s 0 x).captures = (fill r 0 y).captures at hit
  rw [← hit] at eq
  by_cases on : (fill s 0 x).captures = true
  · simp only [on,↓reduceIte,List.cons_append,List.nil_append,List.cons.injEq] at eq
    have same := congrArg State.current e.before
    change s.current = r.current at same
    refine ⟨eq.2,fun _ _ => ?_⟩
    simpa only [fill,same] using eq.1
  simp only [on] at eq
  exact ⟨eq, fun _ h => (on h).elim⟩

theorem Path.compare (left : Path p s l q) (right : Path p r m t)
    (same : blank s = blank r) :
    l.length = m.length ∧ (s = r → l = m → q = t) := by
  induction left generalizing r m t
  · rename_i s stop
    cases right
    · exact ⟨rfl,fun h _ => h⟩
    rename_i active _ _ _
    exact (active ((congrArg State.phase same).symm.trans stop)).elim
  rename_i s x l q active alive pass path ih
  cases right
  · rename_i stop
    exact (active ((congrArg State.phase same).trans stop)).elim
  rename_i y m run live ok rest
  have e : Match s r x y := ⟨same,pass,ok⟩
  obtain ⟨width,agree⟩ := ih rest (e.advance p)
  constructor
  · have eq : (fill s 0 x).captures = (fill r 0 y).captures := e.same
    simp only [List.length_append,event,State.rxEvent,width,eq]
    split <;> rfl
  intro equal records
  obtain ⟨tails,data⟩ := e.cut records
  subst r
  exact agree (congrArg trim ((show Seen s x y from e.ready).tick_eq data p)) tails

theorem returns (l : (ahead a p count g).phase = .completed)
    (r : (ahead a p count h).phase = .completed) :
    (collected a p count g).length = (collected a p count h).length ∧
      (collected a p count g = collected a p count h →
        trim (ahead a p count g) = trim (ahead a p count h)) := by
  obtain ⟨size,same⟩ := (finished l).compare (finished r) rfl
  exact ⟨size,same rfl⟩

theorem stopped (ok : (actual a p count h).phase = .completed) (x : BitVec 2) :
    actual a p count (x :: h) =
      fill (actual a p count h) x (actual a p count h).samplerFirst := by
  have neq : h.isEmpty = false := by
    cases h
    · contradiction
    rfl
  rw [actual,neq]
  generalize actual a p count h = s at ok ⊢
  have eq := move p s x s.samplerFirst s.samplerSecond
  rw [(kept ok p s.samplerSecond).1] at eq
  exact eq

theorem atDeadline (ok : (actual a p count h).phase = .completed) :
    (ahead a p count h).phase = .completed ∧
    fill (actual a p count h) 0 0 = trim (ahead a p count h) := by
  have next : (actual a p count (0 :: h)).phase = .completed := by rw [stopped ok]; exact ok
  have same := shift (a:=a) (h:=h) p 0 0 count
  rw [stopped next,stopped ok] at same
  have done := (congrArg State.phase same).symm.trans ok
  have end' : (ahead a p count h).phase = .completed := done
  refine ⟨end',?_⟩
  have e : fill (actual a p count h) 0 0 = fill (ahead a p count h) 0 0 := same
  rw [e]
  simp [trim,fill,end']

theorem ordinary (l : (actual a p count g).phase = .completed)
    (r : (actual a p count h).phase = .completed) :
    (collected a p count g).length = (collected a p count h).length ∧
      (collected a p count g = collected a p count h →
        fill (actual a p count g) 0 0 = fill (actual a p count h) 0 0) := by
  rw [(atDeadline l).2,(atDeadline r).2]
  exact returns (atDeadline l).1 (atDeadline r).1

end Pinwheel.Collective.Seven.Machine
