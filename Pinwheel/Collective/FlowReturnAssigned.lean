import Pinwheel.Collective.FlowReturnDates

/-! Do not let an unused transmitter fill the terminal hole. -/
namespace Pinwheel.Collective.Flow.Return

open Duplex

variable {ι : Type} {g : List ι} {p q : States ι} {w : List (Action ι)}
  {u v : Action ι} {i : ι} {j : Nat}

def Named (g : List ι) (w : List (Action ι)) :=
  ∀ i ∈ g, ∃ u ∈ w, u.offer i ≠ .silent

theorem heard (key : i ∈ g) (e : u.offer i ≠ .silent) (keep : u.keep = Duplex.full) :
    off (next g (retire u) p i) := by
  by_cases z : p i = .live
  · cases x : u.offer i
    · contradiction
    · have y : (vote g (retire u) p).left := List.any_eq_true.mpr
        ⟨i,key,by simp [offers,retire,state,z,x,off]⟩
      simp only [next,z,update,y]
      simp [retire,x,off]
    have y : (vote g (retire u) p).right := List.any_eq_true.mpr
      ⟨i,key,by simp [offers,retire,state,z,x,off]⟩
    simp only [next,z,update,y]
    simp [retire,x,off] <;> split <;> simp
  have k : Kept [retire u] := by
    intro a h
    rw [List.mem_singleton.mp h]
    exact keep
  exact k.off (by simp [off,z])

theorem spent (key : i ∈ g) (m : ∃ u ∈ w, u.offer i ≠ .silent) (k : Kept w) :
    0 < (play g p (w.map retire)).detectorHits i := by
  induction w generalizing p
  · simp at m
  rename_i u w ih
  obtain ⟨v,a,e⟩ := m
  simp only [List.map_cons,play,payD]
  rcases List.mem_cons.mp a with rfl|h
  · rw [heard key e (k v List.mem_cons_self)]
    simp
    omega
  exact Nat.add_pos_right _ (ih ⟨v,h,e⟩ k.rest)

theorem Named.terminal (z : Named g w) (k : Kept w) (key : i ∈ g) :
    Signal.label g (u::w.map retire) i ≤ w.length := by
  have y := spent (p:=next g u initial) key (z i key) k
  simp [Signal.label,play,payD]
  omega

end Pinwheel.Collective.Flow.Return
