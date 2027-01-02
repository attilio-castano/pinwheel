import Pinwheel.Collective.SevenLatency

/-! A single START supplies the remaining count for
all instructions. A second stream word can be fetched but can
never become the current instruction during this launch. -/
namespace Pinwheel.Collective.Seven.Machine

open Program.StreamingReady

variable {a : Nat} {p : Program} {s r : State a}
  {x y z : BitVec 2} {g h : List (BitVec 2)}

def Has (p : Program) (i : Nat) :=
  ∃ c g, p.fetch i = some (.stream c g)

def Front (p : Program) (pc : BitVec 7) :=
  ∀ i, Has p i → pc.toNat ≤ i

def First (p : Program) (q : Instruction) :=
  ∃ pc : BitVec 7, p.fetch pc.toNat = some q ∧ Front p pc ∧ q.isStream = true

noncomputable def chosen (p : Program) : Instruction := by
  classical
  exact if h : ∃ q, First p q then h.choose else .halt

structure Once (p : Program) (s : State a) : Prop where
  front : s.remaining ≠ 0 → Front p s.pc
  current : s.current.isStream = true → s.current = chosen p
  here : s.phase = .fetch ∨ s.current.isStream = true ∨ ¬ Has p s.pc.toNat

variable {pc : BitVec 7} {q : Instruction}

theorem First.eq (h : First p q) : q = chosen p := by
  unfold chosen
  have ex : ∃ r, First p r := ⟨q,h⟩
  rw [dif_pos ex]
  obtain ⟨i,l,fl,sl⟩ := h
  obtain ⟨j,r,fr,sr⟩ := ex.choose_spec
  have stream (k : Nat) (v) (hit : p.fetch k = some v) (on : v.isStream = true) : Has p k := by
    cases v <;> simp [Instruction.isStream] at on
    exact ⟨_,_,hit⟩
  have same := Nat.le_antisymm (fl _ (stream _ _ r sr)) (fr _ (stream _ _ l sl))
  rw [same,r] at l
  exact (Option.some.inj l).symm

theorem Front.advance (h : Front p pc) (skip : ¬Has p pc.toNat) :
    Front p (pc + 1) := by
  intro i hit
  have eq := h i hit
  have ne : pc.toNat ≠ i := fun e => skip (e.symm ▸ hit)
  change (pc.toNat + 1) % 128 ≤ i
  omega

theorem Once.fetch (o : Once p s) (phase : s.phase = .fetch) :
    Once p (engine p s) := by
  simp only [engine,phase]
  split
  case h_4 =>
    rename_i c g get
    split
    · rename_i eq
      exact ⟨fun h => (h (eq_of_beq eq)).elim,o.current,.inl rfl⟩
    rename_i ne
    have nz : s.remaining ≠ 0 := by simpa using ne
    exact ⟨o.front,fun _ => First.eq ⟨s.pc,get,o.front nz,rfl⟩,.inr (.inl rfl)⟩
  all_goals rename_i get
  all_goals have clear : ¬Has p s.pc.toNat := by simp [Has,get]
  all_goals first | exact ⟨o.front,o.current,.inr (.inr clear)⟩ |
    exact ⟨o.front,by simp [Instruction.isStream],.inr (.inr clear)⟩

theorem Once.high (o : Once p s) (run : s.Progress) (phase : s.phase = .high) :
    Once p (engine p s) := by
  simp only [engine,phase]
  split
  · cases stream : s.current.isStream
    · have clear : ¬Has p s.pc.toNat := o.here.resolve_left (by simp [phase]) |>.resolve_left
        (by simp [stream])
      simp
      exact ⟨fun h => (o.front h).advance clear,o.current,.inl rfl⟩
    have pos := run.active stream (.inr (.inr (.inl phase)))
    have nz : s.remaining ≠ 0 := fun e => by rw [e] at pos; contradiction
    by_cases more : 1 < s.remaining.toNat
    · simp [more]
      exact ⟨fun _ => o.front nz,o.current,.inr (.inl stream)⟩
    have one : s.remaining = 1#16 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    simp [one]
    exact ⟨fun no => (no rfl).elim,o.current,.inl rfl⟩
  exact ⟨o.front,o.current,o.here.resolve_left (by simp [phase]) |> Or.inr⟩

theorem Once.engine_ok (o : Once p s) (run : s.Progress) :
    Once p (engine p s) := by
  by_cases fetch : s.phase = .fetch
  · exact o.fetch fetch
  have keep := o.here.resolve_left fetch
  cases ph : s.phase
  case fetch => contradiction
  case high => exact o.high run ph
  case waiting =>
    simp only [engine,ph]
    split
    · split
      · exact ⟨o.front,o.current,.inr keep⟩
      rename_i off
      exact ⟨fun h => (o.front h).advance (keep.resolve_left off),o.current,.inl rfl⟩
    split <;> exact ⟨o.front,o.current,.inr keep⟩
  all_goals simp only [engine,ph]
  all_goals first | exact ⟨o.front,o.current,.inr keep⟩ |
    (split <;> first | exact ⟨o.front,o.current,.inr keep⟩ |
      (split <;> exact ⟨o.front,o.current,.inr keep⟩))

theorem advance (o : Once p s) (run : s.Progress) (x : BitVec 2) :
    Once p (tick p s x) ∧ (tick p s x).Progress := by
  have full : (fill s 0 x).Progress := ⟨run.remaining,run.active,run.tx,run.rx⟩
  have base : Once p (fill s 0 x) := ⟨o.front,o.current,o.here⟩
  have next := base.engine_ok full
  exact ⟨⟨next.front,next.current,next.here⟩, clock_progress _ _ _ full⟩

theorem single (a : Nat) (p : Program) (count : BitVec 16) (h : List (BitVec 2)) :
    Once p (ahead a p count h) ∧ (ahead a p count h).Progress := by
  induction h
  · have init : Once p (beginAt a p count) :=
      ⟨fun _ _ _ => Nat.zero_le _,by simp [beginAt,State.start,Instruction.isStream],.inl rfl⟩
    exact advance init (State.start_progress ..) _
  rename_i x h ih
  exact advance ih.1 ih.2 x

end Pinwheel.Collective.Seven.Machine
