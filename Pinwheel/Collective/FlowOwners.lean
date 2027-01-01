import Pinwheel.Collective.FlowQuestion

/-! An owner can control arbitrarily many sites. A local observer may
use its own input as well as the public transcript. -/
namespace Pinwheel.Collective.Flow.Question

open Duplex

variable {I V : Type} {g : List I} {x : I → V} {n : Nat} {h : List Bool}
  {q : Plan I V}

def Distributed {Y : Type} (g : List I) (n : Nat) (f : (I → V) → I → Y) :=
  ∃ (q : Plan I V) (read : List Bool → I → V → Y),
    ∀ x i, read (path g q x [] n) i (x i) = f x i

variable {S : Type} {ports : List S} {owner : S → I} {r : Plan S V}

def collect [DecidableEq I] (ports : List S) (owner : S → I) (r : Plan S V) : Plan I V :=
  fun h i v => ports.any fun s => owner s == i && r h s v

theorem regroup [DecidableEq I] (e : ∀ s ∈ ports, owner s ∈ g) :
    ask g (collect ports owner r) x h = ask ports r (x ∘ owner) h := by
  apply Bool.eq_iff_iff.mpr
  simp [pulse,collect]
  grind

theorem regroup_path [DecidableEq I] (e : ∀ s ∈ ports, owner s ∈ g) :
    path g (collect ports owner r) x h n = path ports r (x ∘ owner) h n := by
  induction n generalizing h
  · rfl
  rename_i n ih
  rw [path,path,regroup e,ih]

theorem Heard.replicate [DecidableEq I] {Y : Type} {f : (S → V) → Y}
    (h : Heard ports n f) (e : ∀ s ∈ ports, owner s ∈ g) :
    Heard g n (fun x => f (x ∘ owner)) := by
  obtain ⟨r,read,m⟩ := h
  exact ⟨collect ports owner r,read,fun x => by rw [regroup_path e,m]⟩

theorem replicate_local [DecidableEq I] {Y : Type} {p : Private S V}
    {w : List (Local S V)} (e : ∀ s ∈ ports, owner s ∈ g)
    (read : List Pair → I → V → Y) :
    Distributed g (2*w.length) (fun x =>
      let z := play ports (start p (x ∘ owner)) (schedule (x ∘ owner) w)
      fun i => read z.words i (x i)) := by
  refine ⟨collect ports owner (unroll p w),fun h => read (pairs h),fun x i => ?_⟩
  simp only [regroup_path e,simulates,roundtrip]

structure View where
  phase : Phase
  relay : Nat
  detector : Nat

def view (z : Summary S) (s : S) : View :=
  ⟨z.finish s,z.relayHits s,z.detectorHits s⟩

def replay (p : Private S V) (s : S) (v : V) : List (Local S V) → List Pair → View
  | u::w, f::fs =>
    let q := move p u f
    let y := replay q s v w fs
    ⟨y.phase,(emit p u .silent s v |>.not).toNat+y.relay,(off (q s v)).toNat+y.detector⟩
  | _, _ => ⟨p s v,0,0⟩

variable {p : Private S V} {w : List (Local S V)} {z : S → V}

theorem reconstruct (s : S) :
    let t := play ports (start p z) (schedule z w)
    replay p s (z s) w t.words = view t s := by
  induction w generalizing p
  · rfl
  rename_i u w ih
  let f := vote ports (send u z) (start p z)
  have k := ih (p:=move p u f)
  simp only [schedule,List.map_cons,play,replay]
  unfold schedule at k
  rw [show next ports (send u z) (start p z) = start (move p u f) z from rfl,k]
  rfl

theorem local_out [DecidableEq I] (e : ∀ s ∈ ports, owner s ∈ g)
    (site : I → S) (locality : ∀ i, owner (site i) = i) :
    Distributed g (2*w.length) (fun x i =>
      view (play ports (start p (x ∘ owner)) (schedule (x ∘ owner) w)) (site i)) := by
  have k := replicate_local (w:=w) (p:=p) e (fun fs i v => replay p (site i) v w fs)
  obtain ⟨q,out,h⟩ := k
  refine ⟨q,out,fun x i => ?_⟩
  rw [h]
  have m := reconstruct (w:=w) (p:=p) (z:=x ∘ owner) (ports:=ports) (site i)
  simpa only [Function.comp_apply,locality] using m

end Pinwheel.Collective.Flow.Question
