import Pinwheel.Collective.FlowReturnGap

/-! Connect the real drain pins to both input pins of the adapter. -/
namespace Pinwheel.Collective.Flow.Return

open Duplex

variable {ι : Type} {g : List ι} {p q : States ι} {w : List (Action ι)}
  {u v : Action ι} {i : ι} {j : Nat}
open Line

variable {k d : Nat} {delay : ι → Nat}
open Program.StreamingReady Pipeline
variable {a c b s r f t δ l : Nat} {lag : Nat → Nat}
  {p0 : Program} {h : Execution a p0} {pin : ι → Nat → Bool}
  {label : ι → Nat} {board : Inhibit.Board a ι}

/-- Only wires and the paired raw strobe. No addresses in these assumptions. -/
def Link (h : Execution a p0) (g : List ι) (pin : ι → Nat → Bool)
    (delay : ι → Nat) (lag : Nat → Nat) (s b : Nat) :=
  ∀ t ≤ b, ∃ tick : Bool,
    (h.input (s+t)).rawInputs =
      SelfClock.raw (!(g.any fun i => pin i (s+t-delay i))) tick ∧
    (tick = true ↔ strobe lag t)

theorem Link.read (physical : Link h g pin delay lag s b)
    (pulses : Signal.Pulses g pin label t 12 r)
    (margin : ∀ i ∈ g, delay i ≤ d) (lo : d ≤ c) (origin : s=t+12*l+c) :
    Wired h d l c r (Signal.set g label delay) lag s b := by
  intro j m
  obtain ⟨tick,wire,clock⟩ := physical j m
  refine ⟨_,tick,wire,?_,clock⟩
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,key,z⟩
    have y := margin i key
    obtain ⟨a,b⟩ := (pulses i key _ (by omega)).mp z
    exact ⟨label i, delay i, ⟨i,key,rfl,rfl⟩,y,by omega,by omega⟩
  rintro ⟨j,a,⟨i,key,rfl,rfl⟩,y,x,v⟩
  exact ⟨i,key,(pulses i key _ (by omega)).mpr ⟨by omega,by omega⟩⟩

theorem bridge (head : u.keep = Duplex.full) (keep : Kept w)
    (o : Once w) (z : Named g w)
    (source : Signal.Exit board g g t (u::w.map retire) 8)
    (data : ∀ i ∈ g, delay i ≤ 8)
    (inst : Adapter false h f) (clock : ∀ i, lag i ≤ c) (budget : c+δ ≤ 1)
    (start : f+2 = Signal.origin t (w.length+1) 0 + 12 + 8)
    (pins : Link h g (Signal.track board) delay lag (f+2) (12*w.length+1))
    (quiet : ∀ i ≥ f+2, (h.input i).command ≠ 3) :
    ∃ k ≤ w.length, Least (idle g u w) k ∧
      ∀ (v m : Pair) (i j : Nat), (i=k → m.left ∧ m.right) → j < 12 →
        (Duplex.gate v m j || overlay h f δ i j) = Duplex.gate (addB v (i == k)) m j := by
  obtain ⟨k,len,l⟩ := finite g u w
  have p := source.pulses (m:=0) (date:=Signal.label g (u::w.map retire))
    (fun _ _ => by simp)
  rw [List.length_cons,List.length_map] at p
  have use := (select head keep o z data l).gap (u:=8) (c:=c) (w:=12)
    (by unfold Enough; omega)
  have a := pins.read (l:=1) (c:=8) p data (Nat.le_refl _) start
  refine ⟨k,len,l,?_⟩
  intro v m i j marks size
  apply inst.exact use clock budget _ (fun j e => quiet j (by omega)) marks size
  intro i e
  exact a i (by have := clock k; omega)

end Pinwheel.Collective.Flow.Return
