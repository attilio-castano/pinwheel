import Pinwheel.Collective.FlowRank

/-! Independent contests can be scheduled serially. At the end, everyone
but a losing bidder is still ready to vote for an award. -/
namespace Pinwheel.Collective.Flow.Crew

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι} {s : Pool ι} {x : Mask ι}
  {r q : Race ι} {rs : List (Race ι)} {w : List (Test ι)}

def separate (r q : Race ι) := Outside r.voters q.voters
def independent (rs : List (Race ι)) := rs.Pairwise separate
def entrants (rs : List (Race ι)) (i : ι) := rs.any fun r => r.voters i

def present (g : List ι) (x : Mask ι) (rs : List (Race ι)) :=
  (rs.map Race.voters).all (seen g x)

def lost (g : List ι) (x : Mask ι) (rs : List (Race ι)) (i : ι) :=
  rs.any fun r => loses g x r i

def take (g : List ι) (x : Mask ι) (rs : List (Race ι)) (i : ι) :=
  present g x rs && x i && entrants rs i && !lost g x rs i

def remain (g : List ι) (x : Mask ι) (rs : List (Race ι)) : Mask ι :=
  fun i => x i && !take g x rs i

theorem no_effect (h : separate r q) :
    loses g (enabled (finish g s r.code)) q i = loses g (enabled s) q i := by
  apply Bool.eq_iff_iff.mpr
  rw [loss,loss]
  have u (j : ι) (m : Standings.Member g q.voters j) :
      enabled (finish g s r.code) j = enabled s j := by simp [enabled,bystander (h j m.2)]
  grind

theorem stage {u : Action ι} (h : u ∈ compete rs) :
    u.keep = full ∧ ∀ i, (u.drop i).left = false ∧ u.offer i ≠ .silent := by
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp h
  exact prepared m

theorem locked : lock (compete rs) := by
  exact fun _ m => (stage m).1

theorem temporary_only : temporary (compete rs) := by
  exact fun _ m i => ((stage m).2 i).1

theorem after_races (z : Covers g) (h : independent rs) :
    enabled (finish g s (compete rs)) i = (enabled s i && !lost g (enabled s) rs i) := by
  induction rs generalizing s
  · simp [compete,finish,run,lost]
  rename_i r rs ih
  obtain ⟨p,h⟩ := List.pairwise_cons.mp h
  have e : lost g (enabled (finish g s r.code)) rs i = lost g (enabled s) rs i := by
    apply Bool.eq_iff_iff.mpr
    simp only [lost,List.any_eq_true]
    exact exists_congr fun j => and_congr_right fun m => by rw [no_effect (p _ m)]
  rw [compete,List.flatMap_cons,←compete,finish_append,ih h,e,contest z]
  simp [lost,Bool.and_assoc]

theorem decision (z : Covers g) (h : independent rs) (e : Routes g (rs.map Race.voters) w everybody) :
    finish g (enroll x) (guard w (compete rs) (entrants rs)) = enroll (remain g x rs) := by
  rw [guarded z e locked,close_result z locked temporary_only]
  unfold remain take present
  split <;> congr 1 <;> funext i
  · rw [after_races z h,enter]
    grind
  grind

theorem no_other (h : independent rs) (m : r ∈ rs) (n : q ∈ rs)
    (a : r.voters i = true) (b : q.voters i = true) : r = q := by
  induction rs
  · contradiction
  rename_i j rs ih
  obtain ⟨e,h⟩ := List.pairwise_cons.mp h
  rcases List.mem_cons.mp m with k|k <;> rcases List.mem_cons.mp n with l|l
  · exact k.trans l.symm
  · have := e _ l _ b
    grind
  · have := e _ k _ a
    grind
  exact ih h k l

theorem top (h : independent rs) (m : r ∈ rs) (a : r.voters i = true) :
    take g x rs i = true ↔ present g x rs = true ∧ x i = true ∧
      ∀ j, Standings.Member g r.voters j → x j = true → r.score j ≤ r.score i := by
  have yes : entrants rs i = true := List.any_eq_true.mpr ⟨r,m,a⟩
  have e : lost g x rs i = true ↔ loses g x r i = true := by
    rw [lost,List.any_eq_true]
    constructor
    · rintro ⟨q,n,l⟩
      rwa [no_other h m n a (loss.mp l).1]
    exact fun l => ⟨r,m,l⟩
  simp only [take,yes,Bool.and_eq_true,and_true,Bool.not_eq_true',←Bool.not_eq_true,e,loss,a]
  simp [and_assoc]

theorem staffed (h : independent rs) (m : r ∈ rs) (p : present g x rs = true) :
    ∃ j ∈ g, r.voters j = true ∧ take g x rs j = true := by
  obtain ⟨i,b,a,y⟩ := seen_iff.mp (List.all_eq_true.mp p _ (List.mem_map_of_mem m))
  have f (j : ι) : Standings.Live (encode (enroll x)) j ↔ x j = true := by rw [live,enter]
  have active : Standings.Active g r.voters (encode (enroll x)) := ⟨i,⟨b,y⟩,(f _).mpr a⟩
  obtain ⟨j,z,l,e⟩ := Standings.attained active r.digits
  refine ⟨j,z.1,z.2,(top h m z.2).mpr ⟨p,(f _).mp l,?_⟩⟩
  intro k w t
  exact Nat.le_trans (Standings.upper w ((f _).mpr t)) (Nat.le_of_eq e.symm)

theorem unique {j : ι} (h : independent rs) (m : r ∈ rs)
    (d : ∀ u v, Standings.Member g r.voters u → Standings.Member g r.voters v →
      r.score u = r.score v → u = v)
    (a : Standings.Member g r.voters i) (b : Standings.Member g r.voters j)
    (p : take g x rs i = true) (q : take g x rs j = true) : i = j := by
  obtain ⟨_,i',u⟩ := (top h m a.2).mp p
  obtain ⟨_,j',v⟩ := (top h m b.2).mp q
  exact d _ _ a b (Nat.le_antisymm (v _ a i') (u _ b j'))

end Pinwheel.Collective.Flow.Crew
