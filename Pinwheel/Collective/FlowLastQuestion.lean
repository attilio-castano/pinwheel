import Pinwheel.Collective.FlowSurvivors

/-! Between retirements, membership can only jump to full. At the last
question each membership admits at most two distinct states. -/
namespace Pinwheel.Collective.Flow.Four

open Screen

variable {ι : Type} {g : List ι} {x y a : Mask ι}
  {w v : List (Cmd ι)} {s : State ι} {p : Cmd ι} {b : Bool}

def start (b : Bool) (x : Mask ι) : State ι := (x,if b then x else nobody)
def front (g : List ι) (b : Bool) (w : List (Cmd ι)) (x : Mask ι) :=
  w.foldl (next g) (start b x)
def extreme (s : State ι) := s.2 = nobody ∨ s.2 = s.1

theorem divide (g : List ι) (h : Cmd.retire ∉ w) :
    ∃ l r, w = l ++ r ∧ only r ∧ (l = [] ∨ ∀ s, extreme (l.foldl (next g) s)) := by
  induction w
  · exact ⟨[],[],rfl,trivial,Or.inl rfl⟩
  rename_i p w ih
  obtain ⟨d,u⟩ := not_or.mp (mt List.mem_cons.mpr h)
  obtain ⟨l,r,e,t,q⟩ := ih u
  rcases q with z|q
  · subst l
    rw [List.nil_append] at e
    subst w
    cases p
    · rename_i a
      exact ⟨[.question a],r,rfl,t,Or.inr (by simp [extreme,next]; grind)⟩
    · exact ⟨[],_,rfl,t,.inl rfl⟩
    · exact ⟨[],_,rfl,t,.inl rfl⟩
    · contradiction
  exact ⟨p::l,r,by rw [e]; rfl,t,.inr (fun s => q (next g s p))⟩

theorem jump (h : Cmd.retire ∉ w) :
    (w.foldl (next g) s).1 = s.1 ∨ (w.foldl (next g) s).1 = everybody := by
  induction w generalizing s
  · exact Or.inl rfl
  rename_i p w ih
  obtain ⟨d,u⟩ := not_or.mp (mt List.mem_cons.mpr h)
  rw [List.foldl_cons]
  rcases ih (s:=next g s p) u with l|r
  · rw [l]
    cases p <;> simp [next] at * <;> grind
  exact Or.inr r

theorem first_jump (g : List ι) (h : Cmd.retire ∉ w) :
    (w.foldl (next g) (nobody,nobody)).1 = everybody ∨ ∀ s, (w.foldl (next g) s).1 = s.1 := by
  induction w
  · exact Or.inr (fun _ => rfl)
  rename_i p w ih
  obtain ⟨d,u⟩ := not_or.mp (mt List.mem_cons.mpr h)
  have z (a : Mask ι) : yes g nobody nobody a = false := by simp [yes,offer,nobody]
  by_cases e : p = .wake
  · subst p
    left
    rw [List.foldl_cons,show next g (nobody,nobody) .wake = (everybody,nobody) by simp [next,z]]
    exact (jump (g:=g) (s:=(everybody,nobody)) u).elim id id
  rcases ih u with l|r
  · left
    rw [List.foldl_cons,show next g (nobody,nobody) p = (nobody,nobody) by
      cases p <;> simp [next,z] at *]
    exact l
  right
  intro s
  rw [List.foldl_cons,r]
  cases p <;> simp [next] at *

theorem starts : extreme (start b x) := by
  cases b <;> simp [extreme,start]

theorem pair_limit {F : Mask ι → State ι} (u : Function.Injective F) (e : ∀ a, extreme (F a))
    {a b y : Mask ι} (h : (F x).1 = y) (k : (F a).1 = y) (l : (F b).1 = y) :
    x = a ∨ x = b ∨ a = b := by
  have p := e x
  have q := e a
  have r := e b
  have t (i j : Mask ι) (s : (F i).1 = (F j).1) (v : (F i).2 = (F j).2) : i = j :=
    u (Prod.ext s v)
  unfold extreme at *
  rcases p with p|p <;> rcases q with q|q <;> rcases r with r|r <;> grind

theorem front_ok (h : Cmd.retire ∉ w) (u : Function.Injective (front g b w))
    (e : ∀ y, extreme (front g b w y)) (m : x ≠ nobody) : (front g b w x).1 = x := by
  rcases first_jump g h with t|t
  · have l : (front g b w nobody).1 = everybody := by
      simpa [front,start] using t
    have k : (front g b w everybody).1 = everybody :=
      (jump (g:=g) (s:=start b everybody) h).elim id id
    rcases jump (g:=g) (s:=start b x) h with r|r
    · exact r
    rcases pair_limit u e r l k with a|a|a
    · contradiction
    · exact r.trans a.symm
    exact False.elim (m (funext fun i => by have := congrFun a i; simp [nobody,everybody] at this))
  exact t _

end Pinwheel.Collective.Flow.Four
