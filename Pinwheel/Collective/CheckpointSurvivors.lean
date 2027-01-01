import Pinwheel.Collective.CheckpointConsume

/-! Substitute the independently computed pass bits for the physical state. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}
variable {flags : List (Field ι)} {picks : ι → Bool}

def passes (g : List ι) (c a : Field ι) (d : Nat) (f : ι → Nat)
    (rs : List (List (Entry ι))) : Field ι :=
  fun i => (status g c a d f rs i).pass

def Dedicated (g : List ι) (o : Field ι) (flags : List (Field ι)) :=
  ∀ p ∈ flags, ∀ i ∈ g, p i = true → o i = true

theorem awakeAt (z : Roles g c o) (hi : Member g o i)
    (fit : ∀ i, f i < 2^d) (e : Standings.Aligned d f (slots rs)) :
    awake (assembled g c o a rs).finish i = passes g c a d f rs i := by
  have h := (finalState (a:=a) z hi fit e).1
  unfold passes
  generalize (status g c a d f rs i).pass = b at h ⊢
  cases b
  · simp only [phase,Bool.false_eq_true,if_false] at h
    rcases h with q|q <;> rw [awake,q] <;> rfl
  · have q : (assembled g c o a rs).finish i = .live := h
    rw [awake,q]
    rfl

theorem gate (z : Roles g c o) (fit : ∀ i, f i < 2^d)
    (e : Standings.Aligned d f (slots rs)) (h : Dedicated g o flags) :
    yeses g (awake (assembled g c o a rs).finish) flags =
      yeses g (passes g c a d f rs) flags := by
  apply List.map_eq_map_iff.mpr
  intro p v
  apply Bool.eq_iff_iff.mpr
  simp only [speak,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨i,u,q,l⟩
    exact ⟨i,u,(awakeAt z ⟨u,h p v i u l⟩ fit e).symm.trans q,l⟩
  rintro ⟨i,u,q,l⟩
  exact ⟨i,u,(awakeAt z ⟨u,h p v i u l⟩ fit e).trans q,l⟩

open Program.StreamingReady Pipeline
open Duplex (stop stamp observed)
open Inhibit (Board)
variable {depth height : Nat} {b0 : Board depth ι} {prog readout : Program}
  {meter : Execution depth prog} {rx : Execution height readout} {policy : Skew.Line}
  {start : Nat} {bs : List Bool}

theorem invoke (z : Roles g c o) (fit : ∀ i, f i < 2^d)
    (e : Standings.Aligned d f (slots rs)) (h : Dedicated g o flags)
    (w : yeses g (passes g c a d f rs) flags = bs)
    (v : Connected b0 g meter rx policy start (tape c o a rs) flags) :
    Consumed b0 g rx policy start (tape c o a rs) flags bs := by
  exact consume v ((gate z fit e h).trans w)

end Pinwheel.Collective.Checkpoint
