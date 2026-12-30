import Pinwheel.Collective.EchoWire
import Pinwheel.Collective.ProductLimit

/-! Batch products with a silent third contributor. The first two
participants send only the encoding of their own side of the batch.
All three can answer queries chosen after the transfer. -/
namespace Pinwheel.Collective.Triangle.Record

open Duration

def bits {n : Nat} (x : BitVec n) := List.ofFn (atBit x)

def read : List Bool → M
  | [a,b,c,d,e,f,g] =>
      let x := d ^^ g
      let y := b ^^ x
      let z := c ^^ x
      pack (a ^^ g) (z ^^ f) (y ^^ e) (y ^^ c)
  | _ => 0

abbrev Block := M × M

def localBits (i : Fin 3) (v : Block) : BitVec 7 :=
  if i = 0 then cycle 1 v.1 else if i = 1 then cycle 2 v.2 else 127

def packet (v : Block) := columns (r := 3) (k := 7) (fun i => atBit (localBits i v))

def scan : Nat → List Bool → List M
  | 0, _ => []
  | n+1, v => read (v.take 7) :: scan n (v.drop 7)

variable {t : Nat} {xs : List Block} {u : Echo.Network 3}

theorem stream (i : Fin 3) : Echo.feed (xs.flatMap packet) i =
    xs.flatMap (fun v => bits (localBits i v)) ++ [true] := by
  simp [Echo.feed, List.map_flatMap, packet, columns, column, bits]

theorem observe (v : Block) : (packet v).map all = bits (cycle 1 v.1 &&& cycle 2 v.2) := by
  simp only [packet, columns, List.map_ofFn, bits]
  apply congrArg List.ofFn
  funext j
  rw [Bool.eq_iff_iff]
  simp [column, all, Fin.forall_fin_succ, localBits, atBit]
  have lit : ∀ i : Fin 7, (127#7)[i.val] := by decide +kernel
  exact fun _ _ => lit j

theorem width (xs : List Block) : (xs.flatMap packet).length = 7*xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have len : (packet v).length = 7 := List.length_ofFn
    omega

theorem unpack (v : BitVec 7) (xs : List Bool) :
    (bits v ++ xs).take 7 = bits v ∧ (bits v ++ xs).drop 7 = xs := by
  have len : (bits v).length = 7 := List.length_ofFn
  simpa only [len] using And.intro (List.take_left (l₁ := bits v) (l₂ := xs))
    (List.drop_left (l₁ := bits v) (l₂ := xs))

theorem xorCost : ∀ v : BitVec 7, read (bits v) = readProduct query v := by
  decide +kernel

theorem batches (xs : List Block) :
    scan xs.length ((xs.flatMap packet).map all) = xs.map (fun v => mul v.1 v.2) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons, List.map_append, observe, List.length_cons, scan,
      (unpack _ _).1, (unpack _ _).2, xorCost, multiply, ih]
    rfl

theorem multiplyAll (launch : Echo.OnLine u t true (xs.flatMap packet)) (i : Fin 3)
    (empty : ((u.log i).record (t+1)).captured = []) :
    xs.length ≤ 9 ∧ ((u.node i).state (t+21*xs.length+5)).phase = .completed ∧
    scan xs.length (Echo.stored u i (t+21*xs.length+5)).tail = xs.map (fun v => mul v.1 v.2) := by
  have room := (launch.start i).room
  simp only [Echo.feed, List.length_append, List.length_map, width, List.length_singleton] at room
  obtain ⟨last, rx⟩ := launch.delivered i empty
  rw [width, Echo.stop, ← Nat.mul_assoc] at last rx
  refine ⟨by omega, last, ?_⟩
  rw [show 21 = 3*7 by decide, rx, List.tail_cons, batches]

end Pinwheel.Collective.Triangle.Record
