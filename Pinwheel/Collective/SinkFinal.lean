import Pinwheel.Collective.SinkPulse

/-! A last hit fetches HALT during the first tick of LOW. -/
namespace Pinwheel.Collective.Sink

open Program.StreamingReady Pipeline Cycle

variable {a t n f i j k q m r v : Nat} {p : Program} {h : Execution a p} {d : Profile}
  {c : Cursor} {b : Bool}

structure Last (d : Profile) (h : Execution a p) (t : Nat) : Prop where
  silence : ∀ i, t+2 ≤ i → i < beginTick d t → (h.state i).pins = {}
  stop : (h.state (beginTick d t)).phase = .fetch
  pulse : (h.state (beginTick d t)).pins = held
  done : (h.state (beginTick d t+1)).phase = .completed
  rest : (h.state (beginTick d t+1)).pins = p.idle

theorem On.remainder (on : On d h t c 1) (yes : d.matchAt h t = true)
    (op : c.due = 0) (lo : 1 ≤ i) (hi : i ≤ d.hi.val+1) :
    ∃ u, On d h (t+i) u 0 ∧ u.due = d.stride-i := by
  by_cases e : i = 1
  · subst i
    exact ⟨_,on.fire yes op,by simp [move,op,tick]⟩
  · exact ⟨_,on.later yes op (by omega) (by unfold Profile.stride; omega)
      (.inr (by unfold Profile.stride; omega)),rfl⟩

theorem On.quiet (on : On d h t c 1) (yes : d.matchAt h t = true)
    (op : c.due = 0) (a : t+2 ≤ i) (z : i < beginTick d t) : (h.state i).pins = {} := by
  by_cases e : i = t+2
  · rw [e,on.live.2.2.2.2.2]
    simp [op,Profile.releases]
  · unfold beginTick at z
    obtain ⟨u,next,eq⟩ := on.remainder (i:=i-t-2) yes op (by omega) (by omega)
    have pins := next.live.2.2.2.2.2
    rw [show t+(i-t-2)+2 = i by omega,eq] at pins
    have off : d.releases (d.stride-(i-t-2)) = false := by
      simp [Profile.releases,Profile.stride]
      omega
    simpa [off] using pins

theorem On.terminal (on : On d h t c 0) (eq : c.due = d.lo.val+3) :
    (h.state (t+3)).phase = .fetch ∧ (h.state (t+3)).pc = 1 ∧ (h.state (t+3)).pins = held := by
  rw [ticking h (busy on)]
  obtain ⟨op,_,ph,rem,cd,_⟩ := on.live
  simp [Profile.stage,Profile.down,eq] at ph rem cd
  have zero : (h.state (t+2)).countdown = 0 := BitVec.eq_of_toNat_eq cd
  simp [clock,engine,op,ph,rem,zero,on.pc,Profile.instructionWith,Instruction.isStream,
    Instruction.cell,State.lastCell,Program.Streaming.Cell.basePins,held]

theorem On.last (on : On d h t c 1) (yes : d.matchAt h t = true)
    (op : c.due = 0) (halt : p.fetch 1 = some .halt) : Last d h t := by
  obtain ⟨u,endHigh,eq⟩ := on.remainder yes op (i:=d.hi.val+1) (by omega) (Nat.le_refl _)
  have endStep := endHigh.terminal (by rw [eq]; unfold Profile.stride; omega)
  rw [show t+(d.hi.val+1)+3 = beginTick d t by unfold beginTick; omega] at endStep
  refine ⟨fun _ => on.quiet yes op, endStep.1, endStep.2.2, ?_, ?_⟩
  all_goals rw [ticking h (by simp [endStep.1,Phase.busy])]
  all_goals simp [clock,engine,endStep.1,endStep.2.1,halt,State.stop]

end Pinwheel.Collective.Sink
