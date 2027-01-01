import Pinwheel.Collective.FlowJob
import Pinwheel.Collective.FlowFee

/-! One deliberate silence for every person who enters a job.
A hold does not count as a silence. -/
namespace Pinwheel.Collective.Flow.Crew

open Duplex Screen

variable {ι : Type} {g : List ι} {i : ι} {s : Pool ι} {x : Mask ι}

def headSlot (j : Job ι) := (test j.first.voters j.last.voters everybody).slot
def middleSlots (j : Job ι) := (checks (j.middle.map Race.voters)).map Test.slot
def turn (j : Job ι) := (test j.last.voters j.last.voters j.first.voters).slot

def tailSlots (j : Job ι) :=
  [(test j.last.voters everybody).slot,(test everybody everybody).slot] ++
    Screen.close (compete j.races) (entrants j.races)

def upfront (j : Job ι) := [headSlot j] ++ middleSlots j
variable {j : Job ι}

theorem partition : round j = upfront j ++ ([turn j] ++ tailSlots j) := by
  simp [round,Screen.guard,upfront,headSlot,middleSlots,turn,tailSlots,Job.check,pivot]

theorem plain {u : Action ι} (b : u ∈ middleSlots j) : u.offer i ≠ .silent := by
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp b
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  simp [test,Test.slot,nobody]
  grind

theorem finish_paid {u : Action ι} (b : u ∈ tailSlots j) : u.offer i ≠ .silent := by
  rw [tailSlots,Screen.close] at b
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with (rfl|rfl)|(m|rfl)
  · simp [test,Test.slot,nobody]; grind
  · simp [test,Test.slot,everybody]
  · exact ((stage m).2 i).2
  simp [award]

theorem ready_at_turn (e : good j) (p : j.first.voters i = true) :
    enabled (finish g (enroll x) (upfront j)) i = x i := by
  have u : upfront j = (test j.first.voters j.last.voters everybody ::
      checks (j.middle.map Race.voters)).map Test.slot := rfl
  rw [u,enroll,applied,walk_cons,send_test,streak (avoid e).2]
  have c := (avoid e).1 i p
  have zero (b : Bool) : signal b j.last.voters i = false := by cases b <;> first | rfl | exact c
  simp [enabled,showAt,free,zero]
  grind

theorem counted (e : good j) : Fee.count g (enroll x) (round j) i = (x i).toNat := by
  have h := legal_job (j:=j)
  rw [partition,upfront,valid_append,valid_append,valid_append] at h
  obtain ⟨⟨a,b⟩,c,d⟩ := h
  rw [partition,Fee.join (show Valid (upfront j) from valid_append.mpr ⟨a,b⟩) (valid_append.mpr ⟨c,d⟩),
    Fee.join c d,Fee.none (fun _ m => finish_paid m),Fee.one,Nat.add_zero]
  have v : Fee.count g (enroll x) (upfront j) i =
      (x i && (headSlot j).offer i == .silent).toNat := by
    rw [upfront,Fee.join a b,Fee.none (fun _ m => plain m),Nat.add_zero,Fee.one]
    rw [←show enabled (enroll x) i = free (enroll x i) from rfl,enter]
  rw [v]
  change _ + (enabled _ i && _).toNat = _
  cases p : j.first.voters i
  · simp [headSlot,turn,test,Test.slot,p,everybody] <;> grind
  have q := (avoid e).1 i p
  rw [ready_at_turn e p]
  simp [headSlot,turn,test,Test.slot,p,q]

end Pinwheel.Collective.Flow.Crew
