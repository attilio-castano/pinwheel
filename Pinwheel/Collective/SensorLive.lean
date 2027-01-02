import Pinwheel.Collective.SensorPeer

/-! An installed image and a silent host from the START request.
Keep the previous transfer, queue depth and initial sampler state arbitrary. -/
namespace Pinwheel.Collective.Sensor

open Program.StreamingReady

abbrev Wire := Nat → Bool

def pad (z : Pins) := z.enabled[0] && z.levels[0]

structure Free (s : State a) : Prop where
  free : s.phase = .free
  generation : s.generation = 1
  usable : s.transfer ≠ 65535
  low : pad s.pins = false

def request (n : Nat) (x : Wire) (t : Nat) : Input :=
  {command := if t = 0 then 3 else 0, expectedGeneration := 1,
   startCount := BitVec.ofNat 16 n, rawInputs := if x t then 3 else 2}

def states (s : State a) (p : Program) (n : Nat) (x : Wire) : Nat → State a
  | 0 => s
  | t+1 => step p (request n x t) (states s p n x t)

variable {a n t : Nat} {s : State a} {p : Program} {x y : Wire}

theorem runtime (n x t) : (request n x t).Runtime := by
  by_cases z : t = 0 <;> simp [Program.Streaming.Input.Runtime,request,z]

theorem stays (n x t) : (request n x t).command ≠ 4 := by
  by_cases z : t = 0 <;> simp [request,z]

def live (s : State a) (p : Program) (n : Nat) (x : Wire) : Device a p where
  input := request n x
  state := states s p n x
  runtime := runtime n x
  transition _ := rfl
  quiet _ := rfl
  retain := stays n x

def pin (h : Device a p) : Wire := fun t => pad (h.state t).pins

theorem live_input (s : State a) (p : Program) (n : Nat) (x : Wire) (t : Nat) :
    raw (live s p n x) t = x t := by
  cases w : x t <;> simp [raw,live,request,w]

theorem Free.start (ok : Free s) (p : Program) (x : Wire) (count : n < 65536) :
    Start (live s p n x) 0 n := by
  refine ⟨rfl,?_,?_⟩
  · exact Nat.mod_eq_of_lt count
  simp [live,states,request,State.canStart,ok.free,ok.generation]
  exact ok.usable

theorem same (s : State a) (p : Program) (n : Nat)
    (prior : ∀ i < t, x i = y i) : states s p n x t = states s p n y t := by
  induction t
  · rfl
  rename_i t ih
  have input : request n x t = request n y t := by simp [request,prior t (by omega)]
  rw [states,states,input,ih (fun i hi => prior i (by omega))]

theorem rises_same (prior : ∀ i < t, x i = y i) : rises x t = rises y t := by
  induction t
  · rfl
  rename_i t ih
  rw [rises,rises,ih (fun i hi => prior i (by omega))]
  simp [rise,prior t (by omega),prior (t-1) (by omega)]

theorem causal (s : State a) (p : Program) (n : Nat)
    (prior : ∀ i < t, x i = y i) :
    rises (pin (live s p n x)) t = rises (pin (live s p n y)) t := by
  apply rises_same
  intro i lt
  simp only [pin,live,same s p n (t:=i) (fun j hj => prior j (by omega))]

end Pinwheel.Collective.Sensor
