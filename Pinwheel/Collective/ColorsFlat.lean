import Pinwheel.Collective.ColorsFinite

/-! Without a complete turn there are only two possibilities at the
left of a returning word. A miss or a pair of passes followed by a miss. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}

def Quiet (k : Nat) (u : List Bool) := Returns k u ∧ laps k 0 u = 0

theorem Quiet.next (hk : 3 ≤ k) (h : Quiet k (true::v)) :
    ∃ u, v = true::false::u := by
  rcases Returns.first hk h.1 with bad | ⟨u,_,bad | pair | many⟩
  · contradiction
  · simp at bad
  · exact ⟨u,(List.cons.inj pair).2⟩
  have count := h.2
  rw [many,lap] at count
  omega

theorem Quiet.after (hk : 3 ≤ k) (h : Quiet k (u++[false]++v)) :
    Quiet k v := by
  refine ⟨(cut hk h.1).tail h.1,?_⟩
  have fee := h.2
  rw [apart] at fee
  omega

theorem Quiet.miss (hk : 3 ≤ k) (h : Quiet k v) : Quiet k (false::v) := by
  refine ⟨(rotates hk).seq h.1,?_⟩
  simp [laps,h.2]

theorem Quiet.pair (hk : 3 ≤ k) (h : Quiet k v) :
    Quiet k (true::true::false::v) := by
  refine ⟨(swap_returns hk).seq h.1,?_⟩
  change 2/(k+1)+laps k 0 v = 0
  rw [h.2,Nat.div_eq_of_lt (by omega)]

theorem Quiet.readHead (hk : 3 ≤ k) (h : Quiet k (read (g::w) x))
    (yes : g.val x = true) :
    ∃ f e t, w = f::e::t ∧ f.val x = true ∧ e.val x = false := by
  change Quiet k (g.val x :: read w x) at h
  rw [yes] at h
  obtain ⟨u,p⟩ := Quiet.next hk h
  cases w
  · contradiction
  rename_i f w
  cases w
  · simp [read] at p
  rename_i e t
  simp only [read,List.map_cons,List.cons.injEq] at p
  exact ⟨f,e,t,rfl,p.1,p.2.1⟩

end Pinwheel.Collective.Colors
