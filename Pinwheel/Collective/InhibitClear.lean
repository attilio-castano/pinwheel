import Pinwheel.Collective.InhibitBounds

/-! Private completion dates follow from the credit balances after a blank. -/
namespace Pinwheel.Collective.Inhibit

open Program.StreamingReady Pipeline Cycle Sink

variable {ι : Type} {a t n j : Nat}
  {b : Board a ι} {g : Group ι} {s : States ι} {u : Command ι} {i : ι}
  {r d : Counter ι} {w v : List (Command ι)}

open SelfClock (raw)

/-- Fixed end of the private TX, relative to the end of the last slot. -/
def endTX (t n : Nat) := t+4*n+14

def fetched (x : Port a) (t : Nat) :=
  (x.run.state t).phase.busy ∧ (x.run.state (t+1)).phase = .completed

structure Clear (b : Board a ι) (g : Group ι) (t n : Nat) : Prop where
  stopR : ∀ i ∈ g, (b.r i).image.fetch 1 = some .halt
  stopD : ∀ i ∈ g, (b.d i).image.fetch 1 = some .halt
  /-- From the end of the blank through the last release, S is high, B low,
  and the TX releases Y. Its detector is still connected. -/
  highY : ∀ i ∈ g, ∀ j, t ≤ j → j < endTX t n →
    ((b.r i).run.input j).rawInputs = raw (!out (b.d i).run j) true ∧
    ((b.d i).run.input j).rawInputs = raw (!out (b.d i).run j) false
  lowY : ∀ i ∈ g, ∀ j, endTX t n ≤ j → j ≤ endTX t n+n*12 →
    ((b.d i).run.input j).rawInputs = raw false false

structure Dates (b : Board a ι) (g : Group ι) (t n : Nat) (r d : Counter ι) : Prop where
  relays : ∀ i ∈ g, fetched (b.r i) (t+(n-r i)*4+4)
  detectors : ∀ i ∈ g, fetched (b.d i) (endTX t n+(n-d i)*12+4)

theorem Clear.silent (z : Clear b g t n)
    (ready : Ready b g t initial r d) (i : ι) (key : i ∈ g) (lo : t ≤ j) (hi : j ≤ endTX t n) :
    On detector (b.d i).run j idle (d i) := by
  induction lo
  · exact ready.detectors i key
  · rename_i k lo ih
    have a := ih (by omega)
    apply a.stay (by simp [idle])
    right
    unfold Profile.matchAt
    rw [(z.highY i key k lo hi).2,low,out_pin a.now]
    rfl

theorem Clear.readR (z : Clear b g t n)
    (ready : Ready b g t initial (reserve n r) d) (i : ι) (key : i ∈ g) :
    fetched (b.r i) (t+(n-r i)*4+4) := by
  apply Sink.read (ready.relays i key) rfl _ (z.stopR i key)
  intro j lo hi
  change j ≤ t+(n-r i)*4 at hi
  have e : j < endTX t n := by unfold endTX; omega
  unfold Profile.matchAt
  rw [(z.highY i key j lo e).1,high,out_pin (z.silent ready i key lo (Nat.le_of_lt e)).now]
  rfl

theorem Clear.readD (z : Clear b g t n)
    (ready : Ready b g t initial r (reserve n d)) (i : ι) (key : i ∈ g) :
    fetched (b.d i) (endTX t n+(n-d i)*12+4) := by
  have e : t ≤ endTX t n := by unfold endTX; omega
  apply Sink.read (z.silent ready i key e (Nat.le_refl _)) rfl _ (z.stopD i key)
  intro j lo hi
  change j ≤ endTX t n+(n-d i)*12 at hi
  unfold Profile.matchAt
  rw [z.lowY i key j lo (by omega)]
  rfl

def Prepared (x : Port a) (d : Profile) (t n : Nat) :=
  ∃ f, Start d x.run f (n+1) ∧ f+d.lo.val+4 ≤ t ∧
    ∀ j, f+d.lo.val+2 ≤ j → j < t → d.matchAt x.run j = false

theorem Prepared.waiting {x : Port a} {p : Profile} (ok : Prepared x p t n) :
    On p x.run t idle (n+1) := by
  obtain ⟨f,start,le,miss⟩ := ok
  exact start.blank (Nat.succ_pos _) le miss

/-- From the installed guards' START states to the exact completion dates.
The TX contacts and the host are outside this theorem. -/
theorem program {v : List (Command ι)} (e : v = w++[reset])
    (sr : ∀ i ∈ g, Prepared (b.r i) relay t (active v))
    (sd : ∀ i ∈ g, Prepared (b.d i) detector t (active v))
    (linked : connect b g t v)
    (drainAt : Clear b g (t+12*v.length) (active v)) :
    let x := play g initial v
    watch b g initial t v ∧ observed b g t v.length = x.words ∧
    Dates b g (t+12*v.length) (active v) x.relayHits x.detectorHits := by
  have warm : Ready b g t initial (fixed (active v)) (fixed (active v)) :=
    ⟨fun i key => (sr i key).waiting,fun i key => (sd i key).waiting⟩
  obtain ⟨stop,seen,ans⟩ := uniform linked warm
  have last : (play g initial v).finish = initial := e ▸ ends g initial w
  rw [last] at stop
  exact ⟨seen,ans,drainAt.readR stop,drainAt.readD stop⟩

end Pinwheel.Collective.Inhibit
