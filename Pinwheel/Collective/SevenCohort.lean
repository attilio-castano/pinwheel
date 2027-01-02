import Pinwheel.Collective.SevenBlindSpot

/-! If every listener on one wire selects it for their
record, their common proposal must win. This uses detached samples.
A writer of the wire sees the same two streams in both histories. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

variable {p : Net W} {n t : Nat} {x : Votes} {g h : Log W}
  {i j k : Voter} {b : Bool} {s r : State W} {w : W}
  {u v : Voter → Bool → W} {f : Voter → Bool → Gate W}

theorem Separate.compare (d : p.Separate n u f)
    (all : ∀ m, u m b = u i b → x m = b) (wr : p.writes j (u i b))
    (a : p.Allows x j h) (len : h.length + t = n) :
    ∃ g, p.Allows x j g ∧ g.length = h.length ∧ Shadow x (u i b) u f g h ∧
      p.Locked x j t g b := by
  induction a generalizing t
  · simp at len
    subst t
    exact ⟨[],.start,rfl,⟨fun _ _ => rfl,fun _ => rfl⟩,d.toWired.start (all i rfl) wr⟩
  rename_i h s a edge ih
  rw [List.length_cons] at len
  have before : h.length + (t+1) = n := by omega
  obtain ⟨g,yes,size,z,old⟩ := ih before
  obtain ⟨r,next,same,now⟩ := d.advance all wr z yes (by rw [size,before]) old edge
  exact ⟨r::g,yes.next next,by simp [size],same,now⟩

theorem Wired.off (d : p.Wired n u) (wr : p.writes j (u i b)) (c : Bool) :
    u j c ≠ u i b := by
  by_cases eq : c = b
  · subst c
    exact fun e => (d.cost j b).outside (e.symm ▸ wr)
  have inv : c = !b := by cases c <;> cases b <;> simp_all
  rw [inv]
  exact Ne.symm (d.disjoint i j b)

theorem Separate.cohort (d : p.Separate n u f)
    (all : ∀ m, u m b = u i b → x m = b) (wr : p.writes j (u i b))
    (a : p.Allows x j h) (len : h.length = n) :
    p.Locked x j 0 h b := by
  obtain ⟨g,yes,size,z,old⟩ := d.compare (t:=0) all wr a len
  obtain ⟨m,able,good⟩ : ∃ m, p.writes m (u i b) ∧ m ≠ j := by
    obtain ⟨k,l,hk,hl,ne⟩ := (d.cost i b).two
    by_cases eq : l = j
    · exact ⟨k,hk,eq ▸ ne⟩
    exact ⟨l,hl,eq⟩
  have eq := (d.localView m (x m)).read g h
    (z.1.pair (d.toWired.off able _) (d.toWired.off able _))
  apply d.works.transfer a len good
  exact eq.symm.trans (old m good)

end Net

end Pinwheel.Collective.Seven.Record
