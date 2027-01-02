import Pinwheel.Collective.FlowMetersWidths

/-! The first open tick carries the first missing label with a bounded offset. -/
namespace Pinwheel.Collective.Flow.Line

variable {p w d k t n : Nat} {f g : Nat → Nat → Prop}

def Least (P : Nat → Prop) (k : Nat) := P k ∧ ∀ j < k, ¬P j
def Gap (d : Nat) (f : Nat → Nat → Prop) (k : Nat) :=
  ¬Present d f k ∧ ∀ j < k, Present d f j
def OpenAt (p d : Nat) (f : Nat → Nat → Prop) (t : Nat) :=
  d ≤ t ∧ ¬On p d (p+d) f t

def First (p d : Nat) (f : Nat → Nat → Prop) := Least (OpenAt p d f)

variable {P : Nat → Prop} {a b : Nat}

theorem least (h : P a) : ∃ k, Least P k := by
  induction a using Nat.strongRecOn
  rename_i n ih
  by_cases earlier : ∃ m < n, P m
  · obtain ⟨m,t,p⟩ := earlier
    exact ih m t p
  exact ⟨n,h,fun m t p => earlier ⟨m,t,p⟩⟩

theorem Least.first (h : Least P a) (b0 : P b) : a ≤ b := by
  exact Nat.le_of_not_lt (fun e => h.2 b e b0)

theorem Least.unique (h : Least P a) (v : Least P b) : a = b := by
  exact Nat.le_antisymm (h.first v.1) (v.first h.1)

theorem late (u : 2*d < p) (g : Gap d f k) :
    OpenAt p d f (p*k+2*d) := by
  refine ⟨by omega,?_⟩
  rw [sample (by omega) (by omega) (by omega) (by omega)]
  exact g.1

theorem early (u : 2*d < p) (g : Gap d f k) (e : OpenAt p d f t) :
    p*k + d ≤ t := by
  obtain ⟨m,n⟩ := e
  apply Nat.le_of_not_lt
  intro b
  have y : 0 < p := by omega
  have z : (t-d)/p < k := (Nat.div_lt_iff_lt_mul y).mpr (by rw [Nat.mul_comm];omega)
  obtain ⟨a,h,j⟩ := g.2 _ z
  have lo := Nat.mul_div_le (t-d) p
  have hi := Nat.lt_mul_div_succ (t-d) y
  rw [Nat.mul_succ] at hi
  exact n ⟨_,_,h,j,by omega,by omega⟩

theorem fire (u : 2*d < p) (g : Gap d f k) :
    ∃ a ≤ d, First p d f (p*k+d+a) := by
  obtain ⟨t,h⟩ := least (late u g)
  have x := h.first (late u g)
  have y := early u g h.1
  exact ⟨t-(p*k+d),by omega,by rwa [Nat.add_sub_of_le y]⟩

theorem clocked (u : d < p) (g : Gap d f k) :
    Least (fun j => ¬On p d p f (p*j+(p-1))) k := by
  simp only [Least,sampled u]
  exact ⟨g.1,fun j m h => h (g.2 j m)⟩

end Pinwheel.Collective.Flow.Line
