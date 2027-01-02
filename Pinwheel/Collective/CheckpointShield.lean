import Pinwheel.Collective.CheckpointContact

/-! Replacing the early contacts preserves all outside fees and every public answer. -/
namespace Pinwheel.Collective.Checkpoint

open Assignment (Roles Linked Pulse Late)
open Standings (Field Member Column Live Early retire load)
open Duplex (Action Pair States Phase Offer vote next offers off initial full play)

variable {ι : Type} {g : List ι} {c o a : Field ι} {s t : States ι} {i j : ι}
  {f : ι → Nat} {zs : List Nat} {d k n m : Nat}
variable {q : Entry ι} {ps : List (Entry ι)} {rs : List (List (Entry ι))}
  {p : Option (Entry ι)} {es : List (Option (Entry ι))}

def run (g : List ι) (c o : Field ι) (t : States ι) (es : List (Option (Entry ι))) :=
  play g t (es.map (action c o))

def base (g : List ι) (c : Field ι) (s : States ι) (es : List (Option (Entry ι))) :=
  play g s (es.map (source c))

structure Preserved (g : List ι) (c o : Field ι) (s t : States ι)
    (es : List (Option (Entry ι))) : Prop where
  linked : Linked g c o (base g c s es).finish (run g c o t es).finish
  words : (run g c o t es).words = (base g c s es).words
  r : ∀ i ∈ g, o i = false → (run g c o t es).relayHits i = (base g c s es).relayHits i
  d : ∀ i ∈ g, o i = false → (run g c o t es).detectorHits i = (base g c s es).detectorHits i

theorem shield (z : Roles g c o) (l : Linked g c o s t) :
    Preserved g c o s t es := by
  induction es generalizing s t
  · exact ⟨l,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  rename_i p es ih
  have v := advance (p:=p) z l
  have w := ih v
  have a := congr (congrArg List.cons (echo (p:=p) z l)) w.words
  refine ⟨w.linked,a,?_,?_⟩
  · intro i m h
    have e : offers (action c o p) t i = offers (source c p) s i := by
      rw [offer]; exact Assignment.localOffer (e:=old p) l m h
    have y := congr (congrArg Nat.add (congrArg (fun r => (r != Offer.silent).toNat) e)) (w.r i m h)
    exact y
  · intro i m h
    have y := congr (congrArg Nat.add (congrArg (fun r => (off r).toNat) (v.original i m h)))
      (w.d i m h)
    exact y

def round (ps : List (Entry ι)) := ps.map some ++ [none]

def keys (ps : List (Entry ι)) := ps.map fun v => v.pulse.key

def circuit (rs : List (List (Entry ι))) := rs.flatMap round

def first (g : List ι) (c o : Field ι) (t : States ι) (ps : List (Entry ι)) :=
  run g c o t (round ps)

def heard (g : List ι) (c o : Field ι) (t : States ι) (ps : List (Entry ι)) :=
  (run g c o t (ps.map some)).words.map Pair.right

theorem project : (ps.map some).map (source c) = Standings.scan c (keys ps) := by
  simp [Standings.scan,source,keys,Function.comp_def,old,Assignment.plain]

theorem unroll : (round ps).map (source c) = Standings.roundSlots c (keys ps) := by
  rw [round,List.map_append,project]
  rfl

theorem follow (z : Roles g c o) (l : Linked g c o s t) :
    Linked g c o (Standings.out g c s (keys ps)) (first g c o t ps).finish := by
  have h := (shield (es:=round ps) z l).linked
  rw [base,unroll,Standings.playRound.1] at h
  exact h

theorem actual (z : Roles g c o) (l : Linked g c o s t)
    (r : Standings.Table g c s f zs) (e : Standings.Same d f (keys ps)) :
    heard g c o t ps = Listen.encode ps.length (zs.headD 0) := by
  rw [heard,(shield z l).words,base,project]
  have h : Standings.best g c s (keys ps) = zs.headD 0 := by
    cases zs
    · exact Standings.emptyWin r.absent
    · exact r.max e
  rw [←h,Standings.best]
  have u : (Standings.answers g c s (keys ps)).length = ps.length := by
    simp [Standings.size,keys]
  rw [←u,Listen.decode]
  rfl

theorem silence (h : Early t i) : Early (run g c o t es).finish i ∧
    (run g c o t es).relayHits i = 0 ∧ (run g c o t es).detectorHits i = es.length := by
  have f : Standings.Frozen g i (es.map (action c o)) := by
    apply Standings.freeze
    intro v u
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp u
    cases e <;> rfl
  obtain ⟨b,_,d,r⟩ := f _ h
  exact ⟨b,r,by simpa [run] using d⟩

end Pinwheel.Collective.Checkpoint
