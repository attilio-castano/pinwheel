import Pinwheel.Collective.SevenCohort

/-! Three suppliers of one color must listen to three
distinct wires of that color. Any two have a common writer.
Some opposite wire is missed by at least two of the three. -/
namespace Pinwheel.Collective.Seven.Record

variable {W : Type}

namespace Net

variable {p : Net W} {n t : Nat} {x : Votes} {g h : Log W}
  {i j k : Voter} {b : Bool} {s r : State W} {w : W}
  {u v : Voter → Bool → W} {f : Voter → Bool → Gate W}

theorem Wired.covers (d : p.Wired n u)
    (size : (members (p.Supplier u b)).length = 3)
    (a : p.Supplier u b i) (c : p.Supplier u b j) (ne : i ≠ j) :
    p.writes j (u i b) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨k,m,l,r,diff⟩ := (d.cost i b).two
  have off := (d.cost i b).outside
  have four := subset_size (P:=p.Supplier u b) (l:=[i,j,k,m]) (by simp; grind)
    (by simp [a,c]; exact ⟨⟨i,l⟩,⟨i,r⟩⟩)
  rw [size] at four
  exact Nat.not_succ_le_self _ four

theorem missTwo (f : Voter → W) {m : Voter} (l : f i ≠ f m) :
    ∃ q, (f i ≠ f q ∧ f j ≠ f q) ∨ (f i ≠ f q ∧ f k ≠ f q) ∨
      (f j ≠ f q ∧ f k ≠ f q) := by
  by_cases e : f j = f i ∨ f k = f i
  · exact ⟨m, by grind⟩
  exact ⟨i,by grind⟩

theorem Wired.wedge (d : p.Wired n u) :
    ∃ b i j k q, p.writes j (u i b) ∧ p.writes j (u k b) ∧ u i b ≠ u k b ∧
      u i (!b) ≠ u q (!b) ∧ u k (!b) ≠ u q (!b) := by
  obtain ⟨b,size⟩ := d.trio
  obtain ⟨i,_,a,_⟩ := (d.cost 0 b).two
  obtain ⟨j,k,v,z,ne⟩ := (d.cost i b).two
  have ij := ((d.cost i b).force v).1
  have ik := ((d.cost i b).force z).1
  have si : p.Supplier u b i := ⟨0,a⟩
  have sj : p.Supplier u b j := ⟨i,v⟩
  have sk : p.Supplier u b k := ⟨i,z⟩
  obtain ⟨m,_,w,_⟩ := (d.cost i (!b)).two
  obtain ⟨q,h⟩ := missTwo (i:=i) (j:=j) (k:=k) (m:=m) (fun r => u r (!b))
    (Ne.symm (d.off w _))
  refine ⟨b,?_⟩
  rcases h with h|h|h
  · exact ⟨i,k,j,q,z,d.covers size sj sk ne,Ne.symm (d.off v _),h⟩
  · exact ⟨i,j,k,q,v,d.covers size sk sj ne.symm,Ne.symm (d.off z _),h⟩
  exact ⟨j,i,k,q,d.covers size sj si ij.symm,d.covers size sk si ik.symm,
    Ne.symm (d.off (d.covers size sj sk ne) _),h⟩

end Net

end Pinwheel.Collective.Seven.Record
