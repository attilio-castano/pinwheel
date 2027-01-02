import Pinwheel.Collective.FlowReturnQuestion

/-! One private request moves two addresses. Site and job numbers start at zero. -/
namespace Pinwheel.Collective.Flow.Return

namespace Six

open Duplex Line

variable {bit : Bool} {j : Nat}

def owners := List.range 12

def requests (bit : Bool) : Action Nat :=
  ⟨fun i => if i < 6 then .left else .right,
    fun i => ⟨decide (i < 6) && !(0b110001 + 4*bit.toNat).testBit i,
              decide (6 ≤ i) && !(0b111110).testBit (i-6)⟩, Duplex.full⟩

def job (j : Nat) : Action Nat :=
  ⟨fun i => if i == j then .left else if i == j+6 then .right else .silent,
    fun i => ⟨(j == 2 && i == 4) || (j == 4 && i == 5),i == j+7⟩, Duplex.full⟩

def jobs := (List.range 6).map job
def gapAt (bit : Bool) := idle owners (requests bit) jobs
def gapIndex (bit : Bool) := if bit then 4 else 2
def crewIndex (bit : Bool) := if bit then 2 else 1

def crews := [0,1,2,3]
def names (n : Nat) : Nat → Bool := fun i => i == 3 || n.testBit i
def roster := [3,0,6,7,4,2,0].map names
def chosen (bit : Bool) := ask (gapAt bit) crews roster

def accept := [false,true,false,false]
def proposals (bit : Bool) := (play owners (next owners (requests bit) initial) jobs).words

theorem schedule :
    proposals bit = [⟨true,false⟩,⟨false,true⟩,⟨bit,false⟩,⟨false,true⟩,
                     ⟨!bit,false⟩,⟨bit,true⟩] := by
  cases bit <;> decide +kernel

theorem once_jobs {l : List Nat} (uniq : l.Nodup) (small : ∀ j ∈ l, j < 6) :
    Once (l.map job) := by
  induction l
  · trivial
  rename_i j l ih
  obtain ⟨no,rest⟩ := List.nodup_cons.mp uniq
  rw [List.map_cons]
  refine ⟨?_,ih rest (fun i t => small i (List.mem_cons_of_mem _ t))⟩
  intro i u key live
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp key
  have h := small j List.mem_cons_self
  have a := small k (List.mem_cons_of_mem _ m)
  have ne : j ≠ k := fun e => no (e.symm ▸ m)
  unfold job at live ⊢
  simp only [beq_iff_eq] at live ⊢
  grind

theorem owned : Kept jobs ∧ Once jobs ∧ Named owners jobs := by
  refine ⟨?_,once_jobs List.nodup_range (fun _ => List.mem_range.mp),?_⟩
  · intro u h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl
  intro i key
  have bound := List.mem_range.mp key
  by_cases e : i < 6
  · exact ⟨job i,List.mem_map.mpr ⟨i,List.mem_range.mpr e,rfl⟩,by simp [job]⟩
  refine ⟨job (i-6),List.mem_map.mpr ⟨i-6,List.mem_range.mpr (by omega),rfl⟩,?_⟩
  simp [job,Nat.sub_add_cancel (by omega : 6 ≤ i)]
  split <;> simp

theorem gap : Least (gapAt bit) (gapIndex bit) := by
  unfold gapAt idle
  change Least (fun j => ¬used (proposals bit) j) (gapIndex bit)
  rw [schedule]
  cases bit
  · constructor
    · simp [gapIndex,used,Sounded]
    intro i e
    have : i=0 ∨ i=1 := by simp [gapIndex] at e; omega
    rcases this with rfl|rfl <;> simp [used,Sounded]
  constructor
  · simp [gapIndex,used,Sounded]
  intro i e
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by simp [gapIndex] at e; omega
  rcases this with rfl|rfl|rfl|rfl <;> simp [used,Sounded]

theorem requested : chosen bit j ↔ eligible crews (names (if bit then 4 else 6)) j := by
  constructor
  · rintro ⟨k,x,a,t,y⟩
    rw [a.unique gap] at t
    have m : roster[gapIndex bit]? = some (names (if bit then 4 else 6)) := by cases bit <;> rfl
    rw [m,Option.some.injEq] at t
    exact t ▸ y
  exact fun y => ⟨_,_,gap,by cases bit <;> rfl,y⟩

theorem chosen_first : Least (chosen bit) (crewIndex bit) := by
  constructor
  · rw [requested]
    cases bit
    · exact ⟨1,by decide,by decide,by decide⟩
    exact ⟨2,by decide,by decide,by decide⟩
  intro j e
  rw [requested]
  rintro ⟨i,key,h,rfl⟩
  simp only [crews,List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with rfl|rfl|rfl|rfl <;> cases bit <;> simp [crewIndex,crews,List.idxOf_cons,names] at e h
  exact absurd h (by decide)

open Program.StreamingReady Pipeline

variable {a : Nat} {board : Inhibit.Board a Nat} {prog : Program}
  {reader : Execution a prog} {ext : Nat → Nat → Bool}
  {delay : Nat → Nat}

def retiredJobs (bit : Bool) := requests bit :: jobs.map retire

theorem vacancy (source : Signal.Exit board owners owners 350 (retiredJobs bit) 8)
    (data : ∀ i ∈ owners, delay i ≤ 8) (inst : Adapter false reader 511)
    (pins : Link reader owners (Signal.track board) delay (fun _ => 0) 513 73)
    (quiet : ∀ i ≥ 513, (reader.input i).command ≠ 3) :
    Offers (overlay reader 511 1) 7 (gapAt bit) := by
  obtain ⟨keep,once,each⟩ := owned
  exact fromJobs (n:=jobs.length) (bridge (u:=requests bit) (δ:=1) rfl keep once each source
    data inst (fun _ => Nat.le_refl 0) (by decide) (by decide +kernel) pins quiet)

theorem available (x : Nat → Bool) (key : x ∈ roster) :
    ∃ i ∈ crews, x i = true := by
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp key
  exact ⟨3,by decide,by simp [names]⟩

theorem duty (jobsIn : Offers ext 7 (gapAt bit))
    (fixed : Installed board crews ext 513 (book 4 crews roster))
    (finish : Emits board crews 513 11)
    (wire : ∀ i ∈ crews, delay i ≤ 8) (inst : Adapter true reader 810)
    (pins : Link reader crews (Signal.track board) delay (fun _ => 0) 812 48)
    (quiet : ∀ i ≥ 812, (reader.input i).command ≠ 3) :
    Offers (overlay reader 810 1) 4 (chosen bit) := by
  exact Offers.thenAsk (table:=roster) (δ:=1) jobsIn (by decide) available fixed finish wire inst
    (fun _ => Nat.le_refl 0) (by decide) (by decide +kernel) pins quiet

theorem report {p' : Program} {rx : Execution a p'}
    (crewIn : Offers ext 4 (chosen bit))
    (fixed : Installed board [0] ext 812 (panel accept))
    (measure : Reader board [0] reader ext bothAt 812 (panel accept))
    (clear : Clear board [0] 872 4) (still : Still board [0] 872 4)
    (q : Policy reader rx 812 4 (fun m => m=1)) :
    Cadence.Sample rx 813 (if bit then 878 else 882) ((!bit) = true) := by
  obtain ⟨k,found,x,ans,sample⟩ := Offers.test (xs:=accept) crewIn fixed measure clear still q
  rw [found.unique chosen_first] at ans
  cases bit
  · change some true = some x at ans
    have h := Option.some.inj ans
    subst x
    exact sample
  change some false = some x at ans
  have h := Option.some.inj ans
  subst x
  exact sample

/-- The guard-level contracts for the 63-chip installation. Hypotheses describe starts, contacts, pulses used
for the clocks, image tails, the meter table and custody. No decoded
intermediate value occurs in the hypotheses. -/
theorem repair {providers hub panelBoard : Inhibit.Board a Nat}
    {p1 p2 pq pr : Program} {h1 : Execution a p1} {h2 : Execution a p2}
    {meter : Execution a pq} {rx : Execution a pr} {d1 d2 : Nat → Nat}
    (source : Signal.Exit providers owners owners 350 (retiredJobs bit) 8)
    (data : ∀ i ∈ owners, d1 i ≤ 8) (first : Adapter false h1 511)
    (pins : Link h1 owners (Signal.track providers) d1 (fun _ => 0) 513 73)
    (quiet : ∀ i ≥ 513, (h1.input i).command ≠ 3)
    (booked : Installed hub crews (overlay h1 511 1) 513 (book 4 crews roster))
    (finish : Emits hub crews 513 11)
    (wire : ∀ i ∈ crews, d2 i ≤ 8) (second : Adapter true h2 810)
    (taps : Link h2 crews (Signal.track hub) d2 (fun _ => 0) 812 48)
    (free : ∀ i ≥ 812, (h2.input i).command ≠ 3)
    (read : Installed panelBoard [0] (overlay h2 810 1) 812 (panel accept))
    (measure : Reader panelBoard [0] meter (overlay h2 810 1) bothAt 812 (panel accept))
    (clear : Clear panelBoard [0] 872 4) (still : Still panelBoard [0] 872 4)
    (q : Policy meter rx 812 4 (fun m => m=1)) :
    Cadence.Sample rx 813 (if bit then 878 else 882) ((!bit) = true) := by
  have addressIn := vacancy source data first pins quiet
  have crewIn := duty addressIn booked finish wire second taps free
  exact report crewIn read measure clear still q

end Six

end Pinwheel.Collective.Flow.Return
