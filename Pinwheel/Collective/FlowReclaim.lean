import Pinwheel.Collective.FlowEcho

/-! A spent helper is distinguishable from every retired job after reset.
Count slots even for code allowed to use every detector phase. -/
namespace Pinwheel.Collective.Flow.Silence

open Duplex
open Screen (Mask everybody nobody enroll seen)

variable {ι : Type} {g : List ι} {x y : Mask ι}
  {u v : Action (Option ι)} {w : List (Action (Option ι))}

def five (x : Mask ι) : States (Option ι)
  | none => .a5
  | some i => if x i then .live else .a5

def Returns (g : List ι) (w : List (Action (Option ι))) (x : Mask ι) :=
  Moves (group g) (state x .early) w (state x .ready)

def partialMask (x : Mask ι) := ∃ i, x i = false

theorem entry : forget (five x) = state x .early := by
  funext i
  cases i
  · rfl
  rename_i i
  cases e : x i <;> simp [forget,five,state,enroll,Screen.showAt,nobody,e,hold]

theorem Returns.final (h : Returns g w x) :
    forget (play (group g) (five x) w).finish = state x .ready := by
  obtain ⟨r,a,b⟩ := h
  exact (congrArg Report.finish (a _ entry)).trans b

theorem Returns.flatten (z : partialMask x) (h : Returns g [u,v] x) :
    next (group g) u (five x) = initial := by
  obtain ⟨i,z⟩ := z
  have b := congrFun h.final none
  have a := congrFun h.final (some i)
  funext j
  cases j <;> simp only [initial,forget,play,next,five,z,state,enroll,Screen.showAt,Bool.false_eq_true,↓reduceIte] at b a ⊢
  all_goals generalize vote (group g) v _ = t at *
  all_goals generalize vote (group g) u _ = r at *
  all_goals grind [update,hold]

theorem Returns.positive (h : Returns g w x) : 0 < w.length := by
  cases w
  · exact False.elim (by have e := congrFun h.final none; contradiction)
  simp

theorem Returns.split (a : partialMask x) (h : Returns g w x) : 2 ≤ w.length := by
  obtain ⟨i,z⟩ := a
  rcases w with _|⟨u,_|⟨v,w⟩⟩
  · exact False.elim (by simpa using h.positive)
  · have b := congrFun h.final none
    have c := congrFun h.final (some i)
    simp only [forget,play,next,five,z,state,enroll,Screen.showAt,Bool.false_eq_true,↓reduceIte] at b c
    rw [show update .a5 (vote _ _ _) u.keep (u.drop (some i)) = update .a5 (vote (group g) u (five x)) u.keep (u.drop none) from rfl,b] at c
    contradiction
  simp

theorem Returns.bound (a : partialMask x) (b : partialMask y) (e : x ≠ y)
    (h : Returns g w x) (k : Returns g w y) : 3 ≤ w.length := by
  have z := h.split a
  by_cases bad : 3 ≤ w.length
  · exact bad
  exfalso
  obtain ⟨u,v,rfl⟩ : ∃ u v, w = [u,v] := by
    rcases w with _|⟨u,_|⟨v,_|⟨p,t⟩⟩⟩ <;> simp_all <;> omega
  have t := h.final
  have r := k.final
  rw [play,h.flatten a] at t
  rw [play,k.flatten b] at r
  apply e
  funext i
  have z := congrFun (t.symm.trans r) (some i)
  simp [state,enroll,Screen.showAt,nobody] at z
  grind

end Pinwheel.Collective.Flow.Silence
