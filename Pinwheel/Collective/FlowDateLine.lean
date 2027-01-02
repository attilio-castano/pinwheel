import Pinwheel.Collective.FlowDatePublish

/-! Properly aligned source pulses give the exact polling predicate of the next gate. -/
namespace Pinwheel.Collective.Flow.Signal

open Program.StreamingReady Pipeline
open Rank (Fetch Rest)

variable {a t s i j b n u f : Nat} {p : Program} {h : Execution a p}
  {r : Fin 256} {z : BitVec 3}
open Cycle Sink
open Inhibit (detector relay)
variable {x : Profile} {y : Cursor}
open Inhibit (Board Group out out_pin reserve endTX)
open SelfClock (raw)
variable {ι : Type} {board : Board a ι} {who : Group ι} {k : ι}
  {w : List (Duplex.Action ι)}
variable {team : List ι} {date lag : ι → Nat} {pin : ι → Nat → Bool}
  {m d q : Nat}

def set (team : List ι) (date lag : ι → Nat) (j a : Nat) :=
  ∃ k ∈ team, date k = j ∧ lag k = a

def Pulses (team : List ι) (pin : ι → Nat → Bool) (date : ι → Nat) (s q n : Nat) :=
  ∀ k ∈ team, ∀ i ≥ s, pin k i = true ↔ s+q*date k ≤ i ∧ i < s+q*date k+n

def Wired (h : Execution a p) (team : List ι) (pin : ι → Nat → Bool)
    (lag : ι → Nat) (s t : Nat) :=
  ∀ i, s ≤ i → i ≤ t → (Sense 1 1 h i ↔ ¬∃ k ∈ team, pin k (i-lag k) = true)

theorem labels : Date.Labels (team.map date) (set team date lag) := by
  intro j
  simp only [List.mem_map,set]
  constructor
  · rintro ⟨k,t,rfl⟩
    exact ⟨lag k,k,t,rfl,rfl⟩
  rintro ⟨a,k,t,e,b⟩
  exact ⟨k,t,e⟩

theorem Pulses.read (source : Pulses team pin date s q (q+d))
    (shift : ∀ k ∈ team, lag k ≤ d) (e : d ≤ t) :
    (∃ k ∈ team, pin k (s+t-lag k) = true) ↔ Line.Low q d (set team date lag) t := by
  constructor
  · rintro ⟨k,v,h⟩
    have y := shift k v
    obtain ⟨a,b⟩ := (source k v _ (by omega)).mp h
    exact ⟨date k,lag k,⟨k,v,rfl,rfl⟩,by omega,by omega⟩
  rintro ⟨j,a,⟨k,v,rfl,rfl⟩,h,b⟩
  have y := shift k v
  exact ⟨k,v,(source k v _ (by omega)).mpr ⟨by omega,by omega⟩⟩

theorem connect (source : Pulses team pin date s q (q+d))
    (shift : ∀ k ∈ team, lag k ≤ d) (u : 2*d < q)
    (boot : Boot 1 1 h f) (tail : Tail p z r) (arm : f+2 = s+d) (shape : r.val+4 = q+d)
    (wires : Wired h team pin lag (s+d) (s+q*team.length+2*d)) :
    ∃ a ≤ d, Sends h z (f+1) (s+d+5+q*Date.mex (team.map date)+a) (q+d) := by
  have y := Nat.mul_le_mul_left q (Date.bound (l:=team.map date))
  rw [List.length_map] at y
  have margin : Date.Margin d 0 (set team date lag) := by
    rintro j a ⟨k,v,rfl,rfl⟩
    simpa using shift k v
  have wires' : ∀ t, d ≤ t → t ≤ q * Date.mex (team.map date) + 2*d →
    (Sense 1 1 h (s+t) ↔ ¬Line.Low q d (set team date lag) t) := by
    intro t a b
    rw [wires _ (by omega) (by omega),source.read shift a]
  obtain ⟨i,m,b⟩ := gate boot tail arm shape u wires' labels margin (by simp)
  simp [Date.Window] at b
  exact ⟨i-q*Date.mex (team.map date),by omega,by rwa [show s+d+5+q*Date.mex (team.map date)+
    (i-q*Date.mex (team.map date))=s+d+5+i by omega]⟩

end Pinwheel.Collective.Flow.Signal
