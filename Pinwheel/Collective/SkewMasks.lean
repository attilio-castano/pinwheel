import Pinwheel.Collective.SkewLimit

/-! The two possible extents of a strobe meet only on
the intended side. The other crossover has a whole tick
of simultaneous suppression, including the last row. -/
namespace Pinwheel.Collective.Skew

open Classical Program.StreamingReady Pipeline Strobe
open Alternate (Served Source Spare released high)

variable {bus f t n j i d q r k : Nat} {p : Program} {h : Execution bus p}
variable {s : Source bus} {v : Fin 3} {sp : Spare bus} {lag : Lag}
variable {mode : Duty}
variable {x y c a b : Line} {slots lead last : Nat}

theorem Early.core (clk : Early bus t n c) (le : j ≤ n) :
    c (t+5+12*j+1) := by
  obtain ⟨x,y,z,op,cl,stop,rfl⟩ := clk
  refine ⟨?_,?_,stop.before (by omega)⟩
  · apply openAt op le <;> simp [Duty.start,Duty.passes] <;> omega
  apply openAt cl le <;> simp [Duty.start,Duty.passes] <;> omega

theorem Late.core (clk : Late bus t n c) (lt : j < n) :
    c (t+11+12*j+1) := by
  obtain ⟨x,y,z,op,cl,stop,rfl⟩ := clk
  refine ⟨?_,?_,stop.before (by omega)⟩
  · apply openAt op (Nat.le_of_lt lt) <;> simp [Duty.start,Duty.passes] <;> omega
  apply openAt cl (Nat.le_of_lt lt) <;> simp [Duty.start,Duty.passes] <;> omega

theorem Early.gap (clk : Early bus t n c) (le : j ≤ n) :
    quiet c (t+5+12*j+3) (t+5+12*j+12) := by
  obtain ⟨x,y,z,op,cl,stop,rfl⟩ := clk
  intro i lo hi on
  by_cases first : i ≤ t+12*j+13
  · apply absurd on.2.1
    apply shutAt cl le <;> simp [Duty.start,Duty.passes] <;> omega
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · exact stop.blank (by omega) (by omega) on.2.2
  apply absurd on.1
  apply shutAt op (j := j+1) lt <;> simp [Duty.start,Duty.passes] <;> omega

theorem Late.gap (clk : Late bus t n c) (lt : j < n) :
    quiet c (t+11+12*j+3) (t+11+12*j+12) := by
  obtain ⟨x,y,z,op,cl,stop,rfl⟩ := clk
  intro i lo hi on
  by_cases first : i ≤ t+12*j+14
  · apply absurd on.2.1
    apply shutAt cl (Nat.le_of_lt lt) <;> simp [Duty.start,Duty.passes] <;> omega
  apply absurd on.1
  apply shutAt op (j := j+1) lt <;> simp [Duty.start,Duty.passes] <;> omega

theorem Early.clock (clk : Early bus t n c) :
    Schedule c (fun _ => True) 7 (t+5) (n+1) (t+12*n+18) n := by
  refine ⟨?_,?_,fun _ lt => clk.gap (Nat.le_of_lt_succ lt),?_,?_,?_⟩
  · obtain ⟨x,y,z,op,_,_,rfl⟩ := clk
    intro i lo hi on
    exact op.off (Or.inl rfl) (by simp [Duty.start]; omega) (by simp [Duty.cell,Duty.start]; omega) on.1
  · exact fun _ lt => ⟨fun _ => clk.core (Nat.le_of_lt_succ lt),fun no => False.elim (no trivial)⟩
  · obtain ⟨x,y,z,_,_,stop,rfl⟩ := clk
    exact fun i lo hi on => stop.blank (by omega) hi on.2.2
  · obtain ⟨x,y,z,op,cl,stop,rfl⟩ := clk
    exact fun _ le => stop.clear op cl le
  obtain ⟨x,y,z,_,_,stop,rfl⟩ := clk
  exact fun _ lt => stop.shut lt

theorem Late.clock (clk : Late bus t n c) :
    Schedule c (fun _ => True) 13 (t+11) n (t+12*n+18) n := by
  refine ⟨?_,?_,fun _ lt => clk.gap lt,?_,?_,?_⟩
  · obtain ⟨x,y,z,op,_,_,rfl⟩ := clk
    intro i lo hi on
    exact op.off (Or.inr rfl) (by simp [Duty.start]; omega) (by simp [Duty.cell,Duty.start]; omega) on.1
  · exact fun _ lt => ⟨fun _ => clk.core lt,fun no => False.elim (no trivial)⟩
  · obtain ⟨x,y,z,_,_,stop,rfl⟩ := clk
    exact fun i lo hi on => stop.blank (by omega) hi on.2.2
  · obtain ⟨x,y,z,op,cl,stop,rfl⟩ := clk
    exact fun _ le => stop.clear op cl le
  obtain ⟨x,y,z,_,_,stop,rfl⟩ := clk
  exact fun _ lt => stop.shut lt

end Pinwheel.Collective.Skew
