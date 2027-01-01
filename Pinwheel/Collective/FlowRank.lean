import Pinwheel.Collective.FlowGuard
import Pinwheel.Collective.StandingsWinner

/-! Run an existing most-significant-first contest on an arbitrary incoming
pool. Only participants in the contest may be put on hold. -/
namespace Pinwheel.Collective.Flow.Crew

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι} {s : Pool ι} {x : Mask ι}

structure Race (ι : Type) where
  voters : Mask ι
  bids : List (Mask ι)

variable {r : Race ι} {rs : List (Race ι)}

def Race.digits (r : Race ι) : List (Standings.Column ι) :=
  r.bids.map fun a => ⟨a,nobody⟩

def Race.score (r : Race ι) := Standings.score r.digits
def Race.code (r : Race ι) := Standings.scan r.voters r.digits

def loses (g : List ι) (x : Mask ι) (r : Race ι) (i : ι) :=
  r.voters i && g.any fun j => r.voters j && x j && decide (r.score i < r.score j)

def compete (rs : List (Race ι)) := rs.flatMap Race.code

theorem prepared {a : Action ι} (h : a ∈ r.code) :
    a.keep = full ∧ ∀ i, (a.drop i).left = false ∧ a.offer i ≠ .silent := by
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  simp [Standings.digit,nobody]
  grind

theorem valid : Valid r.code := by
  intro a m
  exact .inl (by rw [(prepared m).1]; rfl)

theorem live : Standings.Live (encode s) i ↔ enabled s i = true := by
  unfold Standings.Live encode enabled free
  cases s i <;> decide +kernel

theorem live_after : enabled (finish g s r.code) i = true ↔
    Standings.Live (Standings.result g r.voters (encode s) r.digits).finish i := by
  have h := congrArg Report.finish (ordered_macro (s:=s) (g:=g) (valid (r:=r)) _ decode_encode)
  rw [enabled,finish,←h]
  change free (hold ((play g (encode s) r.code).finish i)) = true ↔
    (play g (encode s) r.code).finish i = .live
  cases (play g (encode s) r.code).finish i <;> decide +kernel

theorem loss : loses g x r i = true ↔
    r.voters i = true ∧ ∃ j, Standings.Member g r.voters j ∧ x j = true ∧ r.score i < r.score j := by
  simp [loses,Standings.Member,and_assoc]

theorem bystander (e : r.voters i = false) : finish g s r.code i = s i := by
  unfold Race.code Standings.scan
  generalize r.digits = l
  induction l generalizing s
  · rfl
  rename_i b l ih
  rw [List.map_cons,finish_cons,ih,step]
  cases s i <;> simp [advance,Standings.digit,e,full]

theorem participant (m : Standings.Member g r.voters i) :
    enabled (finish g s r.code) i = true ↔ enabled s i = true ∧ ¬loses g (enabled s) r i = true := by
  rw [live_after,Standings.tied m,live,loss]
  refine and_congr_right (fun p => ?_)
  have e := live.mpr p
  constructor
  · rintro k ⟨_,j,a,b,h⟩
    have y := Standings.upper (xs:=r.digits) a (live.mpr b)
    exact Nat.not_lt_of_le (Nat.le_trans y (Nat.le_of_eq k.symm)) h
  intro v
  apply Nat.le_antisymm (Standings.upper m e)
  obtain ⟨j,a,b,h⟩ := Standings.attained (g:=g) (c:=r.voters) (s:=encode s) ⟨i,m,e⟩ r.digits
  rw [←h]
  exact Nat.le_of_not_lt (fun k => v ⟨m.2,j,a,live.mp b,k⟩)

theorem contest (h : Covers g) : enabled (finish g s r.code) i =
    (enabled s i && !loses g (enabled s) r i) := by
  cases e : r.voters i
  · simp [enabled,bystander e,loses,e]
  apply Bool.eq_iff_iff.mpr
  rw [participant ⟨h _,e⟩]
  simp

end Pinwheel.Collective.Flow.Crew
