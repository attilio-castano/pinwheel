import Pinwheel.Collective.TimedMenu

/-! Each successful rule has its own date above the whole failure
range. Later guards cannot change an earlier success. -/
namespace Pinwheel.Collective.Timed

open Classical Skew
variable {a b c : Plan} {word : Line} {g h : Group} {v : Veto}
variable {s t u j i r k l d m q : Nat}
variable {lo base mid hi n w : Nat} {P Q : Prop}

namespace Menu

def Selects (word : Line) (p : Menu) (base : Nat) :=
  Inside (p.emit base).sends 0 (p.top base) ∧
    ∀ s, s ≤ base → ∃ j, Runs word (p.emit base) s j ∧
      j ≤ p.top base ∧ j-(base+p.internal) = p.score word

variable {x : Formula} {p : Menu}

theorem solo (x : Formula) (word : Line) (base : Nat) :
    Selects word (.last x) base := by
  have cert := x.correct word (lo := 0) (base := base) (hi := base+x.width+1)
    (Nat.zero_le _) (by omega)
  refine ⟨cert.bound,?_⟩
  intro s le
  obtain ⟨j,run,out⟩ := cert.works s (Nat.zero_le _) le
  refine ⟨_,run,?_⟩
  rw [top,count,internal,score]
  split <;> rcases out with ⟨_,_⟩|⟨_,_⟩ <;> first | contradiction | omega

theorem compose (item : Correct (x.emit 0 base ((first x p).top base))
      word 0 base x.width ((first x p).top base) (x.truth word))
    (one : Runs word (x.emit 0 base ((first x p).top base)) s u)
    (two : Runs word (p.emit (base+x.width)) u j)
    (settled : x.truth word → u = j) :
    Runs word ((first x p).emit base) s j := by
  rw [emit]
  split
  · rename_i simple
    apply one.splice two
    intro i gt le _
    exact (item.flat simple).2 (fun yes => by have := settled yes; omega) i
  exact one.series two

theorem Selects.add (rest : Selects word p (base+x.width)) :
    Selects word (.first x p) base := by
  have endAt := following x p base
  have room : base+x.width < (first x p).top base := by rw [endAt,top]; omega
  have item := x.correct word (Nat.zero_le _) room
  obtain ⟨bound,tail⟩ := rest
  constructor
  · have safe := item.bound.append (bound.grow (Nat.le_refl _) (show p.top (base+x.width)
        ≤ (first x p).top base by omega))
    simp only [emit]
    split
    · rw [(Plan.splice_cost _ _).2]
      exact safe
    rw [(Plan.series_cost _ _).2]
    exact safe
  intro s le
  obtain ⟨u,one,ans⟩ := item.works s (Nat.zero_le _) le
  rcases ans with ⟨yes,eq⟩|⟨no,lt⟩
  · have stay := fixed (a := p.emit (base+x.width)) (word := word) (i := u)
      (bound.ends (by omega))
    refine ⟨u,compose item one stay (fun _ => rfl),by omega,?_⟩
    rw [score,if_pos yes,eq,top,count]
    omega
  obtain ⟨j,two,fit,score'⟩ := tail u lt
  refine ⟨j,compose item one two (fun yes => False.elim (no yes)),by omega,?_⟩
  rw [score,if_neg no,internal]
  omega

theorem correct (p : Menu) (word : Line) (base : Nat) : Selects word p base := by
  induction p generalizing base
  · exact solo _ _ _
  rename_i x p ih
  exact (ih (base+x.width)).add

end Menu

end Pinwheel.Collective.Timed
