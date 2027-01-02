import Pinwheel.Collective.SensorWords

/-! All listener pulses are disabled. The second wait is fetched so
that the first physical test lies inside the last gap. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

structure Silent (h : Device a p) (t : Nat) (j : BitVec 7) (n : Nat) : Prop where
  cut : Cut (h.state t) j n (.collecting [])
  pins : Shows h {} 1 (t+1)

variable {a t u n : Nat} {p : Program} {j : BitVec 7} {h : Device a p}

theorem Silent.delay (ok : Silent h t j n) (l : Fin 256)
    (row : p.fetch j.toNat = some (pause l).op) :
    Silent h (t+1+(pause l).period) (j+1) n := by
  obtain ⟨⟨first,second⟩,next,pin⟩ := ok.cut.pulse row rfl
  exact ⟨next,((ok.pins.join first).join second).last pin⟩

theorem Silent.acquire (ok : Silent h (t+1) j n) (row : p.fetch j.toNat = some listen)
    (lo : t ≤ u) (off : ∀ i, t ≤ i → i < u → raw h i = false)
    (on : raw h u = true) :
    Silent h (u+3) (j+1) n := by
  obtain ⟨next,pin⟩ := ok.cut.wait (z:={}) (g:=high .unbounded) row lo (Or.inl rfl)
    (by simpa only [rising] using off) (by rwa [rising])
  exact ⟨next,ok.pins.join pin⟩

variable {r : Plan} {observer : Device a r.chip} {x : Label} {e : Nat}

theorem Mounted.launch (ok : Mounted observer x t e) :
    Silent observer (t+3) 1 r.count := by
  obtain ⟨cut,start⟩ := ok.start.fetch
  have first : Silent observer 1 0 r.count := by
    refine ⟨cut,?_⟩
    intro i lo hi
    rw [show i=1 by omega]
    exact start
  apply first.acquire (t:=0) _ (Nat.zero_le t)
  · intro i _ lt
    rw [ok.signal,startLow lt]
  · rw [ok.signal,startHigh]
  exact r.waits

theorem Mounted.begins (ok : Mounted observer x t e) :
    Silent observer (r.origin t e+3) r.streamPC r.count := by
  unfold Plan.origin Plan.streamPC
  cases ref : r.ref
  case data => exact ok.launch
  case timer => exact ok.launch.delay 236 (Plan.row (by simp [Plan.source,ref]))
  have next : Silent observer (t+238+1) 2 r.count :=
    ok.launch.delay 232 (Plan.row (by simp [Plan.source,ref]))
  change Silent observer (t+(240+e)+3) 3 _
  rw [← Nat.add_assoc]
  apply next.acquire (Plan.row (by simp [Plan.source,ref])) (by omega)
  · intro i lo hi
    rw [ok.signal,gap (by omega) hi]
  rw [ok.signal,alignedHigh]

theorem Mounted.train (ok : Mounted observer x t e) :
    Train observer r.pick r.streamPC (r.origin t e+4) r.count [] := by
  exact ok.begins.cut.receive r.reads.1 r.reads.2.1 r.size.1 r.size.2

theorem Mounted.read (ok : Mounted observer x t e) :
    Result observer (r.stop t e) (r.word x e) := by
  have cut := ok.train.cut
  rw [ok.word,List.nil_append] at cut
  exact cut.halt r.reads.2.2

theorem Mounted.passive (ok : Mounted observer x t e) (lo : 1 ≤ u) :
    (observer.state u).pins = {} := by
  by_cases early : u < r.origin t e+4
  · exact ok.begins.pins _ lo early
  by_cases late : r.stop t e ≤ u
  · exact ok.read.idle _ late
  unfold Plan.stop at late
  by_cases last : u = r.origin t e+4+r.pick.period*r.count
  · rw [last,ok.train.pins,r.passive.1]
  rw [ok.train.drive (by omega) (by omega)]
  simp [r.passive.1,r.passive.2]

end Pinwheel.Collective.Sensor
