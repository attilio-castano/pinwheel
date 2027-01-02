import Pinwheel.Collective.FlowRoles

/-! At least two roles. Anyone who does not bid for the first role
stays silent in the first slot. Give the other people a silence at
the first pivot question. Nobody will have put them on hold yet. -/
namespace Pinwheel.Collective.Flow.Crew

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι} {s : Pool ι} {x : Mask ι}
  {r q : Race ι} {rs : List (Race ι)} {w : List (Test ι)}

structure Job (ι : Type) where
  first : Race ι
  middle : List (Race ι)
  last : Race ι

def Job.races (j : Job ι) := j.first :: (j.middle ++ [j.last])
def Job.check (j : Job ι) :=
  pivot j.first.voters j.last.voters everybody (j.middle.map Race.voters)
    everybody j.first.voters

def round (j : Job ι) := guard j.check (compete j.races) (entrants j.races)
def good (j : Job ι) := independent j.races
def after (g : List ι) (x : Mask ι) (j : Job ι) := remain g x j.races

def slots (j : Job ι) :=
  j.races.length + 3 + (j.races.map fun r => r.bids.length).sum

variable {j : Job ι}

theorem avoid (e : good j) : Outside j.last.voters j.first.voters ∧
    ApartFrom j.last.voters (j.middle.map Race.voters) := by
  obtain ⟨p,h⟩ := List.pairwise_cons.mp e
  constructor
  · have a := p j.last (by simp)
    unfold separate Outside at *
    grind
  rintro _ m
  obtain ⟨b,l,rfl⟩ := List.mem_map.mp m
  have a := (List.pairwise_append.mp h).2.2 b l j.last List.mem_cons_self
  unfold separate Outside at *
  grind

theorem route (e : good j) : Routes g (j.races.map Race.voters) j.check everybody := by
  simp only [Job.races,List.map_cons,List.map_append,List.map_nil]
  exact tight (avoid e).2

theorem legal_job : Valid (round j) := by
  exact regular locked

theorem transition (z : Covers g) (e : good j) :
    finish g (enroll x) (round j) = enroll (after g x j) := by
  exact decision z e (route e)

theorem duration : (round j).length = slots j := by
  have len (q : Race ι) : q.code.length = q.bids.length := by
    simp [Race.code,Race.digits,Standings.scan]
  simp [round,Screen.guard,Screen.close,compete,List.length_flatMap,slots,Job.check,tight_length,len]
  simp [Job.races]
  omega

def before (j : Job ι) := j.check.map Test.slot ++ compete j.races

theorem split_round : round j = before j ++ [award (entrants j.races)] := by
  exact (List.append_assoc _ _ _).symm

theorem awake {d : Mask ι} : (answers g (award d) s).left = true ↔ ∃ i ∈ g, enabled s i = true := by
  simp [answers,send,award,enabled]

theorem announces (z : Covers g) (e : good j) :
    (answers g (award (entrants j.races)) (finish g (enroll x) (before j))).left = present g x j.races := by
  apply Bool.eq_iff_iff.mpr
  rw [awake,before,enroll,finish_append,(route e).finish z]
  rw [←present]
  cases p : present g x j.races
  · change (∃ i ∈ g, enabled (finish g (blocked x) (compete j.races)) i = true) ↔ _
    rw [frozen locked]
    simp [enabled,blocked,showAt,everybody,free] <;> grind
  obtain ⟨i,m,_,t⟩ := staffed e (show j.first ∈ j.races from List.mem_cons_self) p
  refine iff_of_true ⟨i,m,?_⟩ rfl
  change enabled (finish g (enroll x) (compete j.races)) i = true
  rw [after_races z e,enter]
  simp only [take,Bool.and_eq_true] at t
  grind

end Pinwheel.Collective.Flow.Crew
