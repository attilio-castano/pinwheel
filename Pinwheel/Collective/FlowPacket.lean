import Pinwheel.Collective.FlowPeriodicDevice

/-! The split emitter. Even ticks carry private control and the strobe.
The renewal emitter is delayed by a tick. Bits are in chronological TX order. -/
namespace Pinwheel.Collective.Flow.Packet

open Duplex
open Screen (Mask)

variable {ι α : Type} {w : List (Action ι)} {i : ι} {k j : Nat}

def frame (f : Nat → Bool) := (List.range 6).map f

def stream (xs : List α) (f : α → Nat → Bool) (tail : List Bool) :=
  xs.flatMap (fun a => frame (f a)) ++ tail

def site (i : ι) (w : List (Action ι)) :=
  stream (close w) (fun u j => !pull u i (2*j)) (List.replicate (2*w.length+7) true)

def renewal (w : List (Action ι)) :=
  stream (close w) (fun u j => !marker u.keep (2*j+1)) (List.replicate (2*w.length+6) true)

def enable (n : Nat) :=
  stream (List.range (n+1)) (fun _ j => strobe (2*j)) []

def meter (n : Nat) (schedule : Nat → Pair) :=
  stream (List.range n) (fun k j => Duplex.select (schedule k) (2*j)) (List.replicate 7 false)

def policy (n : Nat) (low : Bool) :=
  (List.range (n+1)).map (fun k => decide (if low then k+1 = n else k = n))

def expand (b : Bool) := [!b,b,b,!b,true,true]

theorem stream_size (xs : List α) (f : α → Nat → Bool) (tail : List Bool) :
    (stream xs f tail).length = 6*xs.length + tail.length := by
  induction xs
  · simp [stream]
  rename_i a xs ih
  simp only [stream,List.flatMap_cons,List.append_assoc]
  rw [List.length_append,← stream,ih]
  simp [frame]
  omega

theorem stream_bit {xs : List α} {a : α} (f : α → Nat → Bool) (tail : List Bool)
    (h : xs[k]? = some a) (r : j < 6) :
    (stream xs f tail)[6*k+j]? = some (f a j) := by
  induction xs generalizing k
  · simp at h
  rename_i b xs ih
  have size : (frame (f b)).length = 6 := by simp [frame]
  simp only [stream,List.flatMap_cons,List.append_assoc]
  cases k
  · simp at h
    subst b
    rw [List.getElem?_append_left (by simp [size,r])]
    simp [frame,List.getElem?_range r]
  rename_i k
  rw [List.getElem?_append_right (by omega),size,show 6*(k+1)+j-6 = 6*k+j by omega]
  exact ih (by simpa using h)

theorem local_bit {a : Action ι} (h : (close w)[k]? = some a) (r : j < 6) :
    (site i w)[6*k+j]? = some (!pull a i (2*j)) := by
  exact stream_bit _ _ h r

theorem renewal_bit {a : Action ι} (h : (close w)[k]? = some a) (r : j < 6) :
    (renewal w)[6*k+j]? = some (!marker a.keep (2*j+1)) := by
  exact stream_bit _ _ h r

theorem enable_bit {n : Nat} (p : k ≤ n) (r : j < 6) :
    (enable n)[6*k+j]? = some (strobe (2*j)) := by
  exact stream_bit _ _ (List.getElem?_range (by omega : k < n+1)) r

theorem meter_bit {n : Nat} (schedule : Nat → Pair) (p : k < n) (r : j < 6) :
    (meter n schedule)[6*k+j]? = some (Duplex.select (schedule k) (2*j)) := by
  exact stream_bit _ _ (List.getElem?_range p) r

theorem policy_bit {n : Nat} (low : Bool) (h : k ≤ n) :
    (policy n low)[k]? = some (decide (if low then k+1 = n else k = n)) := by
  simp [policy,List.getElem?_range (by omega : k < n+1)]

theorem lengths (w : List (Action ι)) (i : ι) (schedule : Nat → Pair) (low : Bool) :
    (site i w).length = 8*w.length + 13 ∧
    (renewal w).length = 8*w.length + 12 ∧
    (enable w.length).length = 6*w.length + 6 ∧
    (meter w.length schedule).length = 6*w.length + 7 ∧
    (policy w.length low).length = w.length+1 := by
  simp only [site,renewal,enable,meter,policy,stream_size,close,List.length_append,
    List.length_replicate,List.length_range,List.length_map,List.length_nil,List.length_cons]
  simp [Nat.mul_add]
  omega

theorem binary (m : Bool × Mask ι) :
    frame (fun j => !pull (Binary.emit m) i (2*j)) = expand (m.2 i) := by
  unfold frame
  rw [show List.range 6 = [0,1,2,3,4,5] by rfl]
  simp [Binary.emit,pull,strobe,key,drive,expand]
  cases m.2 i <;> decide

theorem packed (p : List (Bool × Mask ι)) :
    site i (p.map Binary.emit) =
    (p.map (fun a => a.2 i)).flatMap expand ++
      [false,false,true,true,true,true] ++ List.replicate (2*p.length+7) true := by
  simp only [site,close,stream,List.flatMap_append,List.flatMap_map,binary,
    List.length_map]
  rfl

def markers (bs : List Bool) :=
  bs.flatMap (fun b => frame (fun j => !marker ⟨!b,b⟩ (2*j+1))) ++
    [true,true,true,true,true,true] ++ List.replicate (2*bs.length+6) true

theorem marker_stream (p : List (Bool × Mask ι)) :
    renewal (p.map Binary.emit) = markers (p.map Prod.fst) := by
  simp only [renewal,markers,close,stream,List.flatMap_append,List.flatMap_map,List.length_map]
  rfl

theorem fixed_renewal {n : Nat} (f : Colors.SetOf n → Colors.SetOf n) (x : Colors.SetOf n) (i : Fin n) :
    renewal (Periodic.tape f x i) = markers (Periodic.rhythm (Periodic.limit n+3)) := by
  rw [Periodic.tape,marker_stream,Periodic.public_clock]

end Pinwheel.Collective.Flow.Packet
