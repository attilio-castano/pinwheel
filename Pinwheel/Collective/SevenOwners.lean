import Pinwheel.Collective.SevenTranscript

/-! Counting possible drivers even when each voter changes the
lane with the proposal. The incidence argument is independent of
their code and the number of physical connections. -/
namespace Pinwheel.Collective.Seven.Record

namespace Net

/-- Can driver j force voter i to choose b when i proposes b? -/
abbrev Risks := Voter → Bool → Voter → Prop

structure Prices (r : Risks) : Prop where
  outside : ∀ i b, ¬r i b i
  two : ∀ i b, ∃ j k, r i b j ∧ r i b k ∧ j ≠ k
  exclusive : ∀ {i k j b}, r i b j → r k (!b) j → i = k

def Mixed (r : Risks) (i j : Voter) := r i false j ∧ r i true j

def Owner (r : Risks) (i : Voter) := ∃ j, Mixed r i j

def Pure (r : Risks) (b : Bool) (j : Voter) :=
  (∃ i, r i b j) ∧ ¬∃ i, r i (!b) j

noncomputable def members (P : Voter → Prop) : List Voter := by
  classical
  exact (List.finRange 7).filter (fun i => decide (P i))

variable {r : Risks} {i j k m : Voter} {b : Bool}
  {P Q : Voter → Prop} {l : List Voter}

@[simp] theorem contains : i ∈ members P ↔ P i := by
  classical
  simp [members,List.mem_finRange]

theorem members_nodup (P) : (members P).Nodup := by
  unfold members
  apply List.Pairwise.filter
  exact List.nodup_finRange 7

theorem limit (distinct : l.Nodup) : l.length ≤ 7 := by
  have h : l ⊆ List.finRange 7 := fun {_} _ => List.mem_finRange _
  simpa using distinct.length_le_of_subset h

theorem subset_size (distinct : l.Nodup) (sub : ∀ j ∈ l, P j) :
    l.length ≤ (members P).length := by
  exact distinct.length_le_of_subset fun {_} h => contains.mpr (sub _ h)

theorem exists_extra (distinct : l.Nodup) (more : (members P).length < l.length) :
    ∃ i ∈ l, ¬P i := by
  apply Classical.byContradiction
  intro bad
  exact (Nat.not_le_of_gt more) (subset_size distinct
    (fun i h => Classical.byContradiction fun no => bad ⟨i,h,no⟩))

theorem ordinary (few : (members P).length < 7) : ∃ i, ¬P i := by
  obtain ⟨i,_,a⟩ := exists_extra (List.nodup_finRange 7) (by simpa using few : (members P).length < _)
  exact ⟨i,a⟩

theorem Prices.solo (cost : Prices r) (notOwner : ¬Owner r i)
    (hit : r i b j) : Pure r b j := by
  refine ⟨⟨i,hit⟩,?_⟩
  rintro ⟨k,other⟩
  have eq := cost.exclusive hit other
  subst k
  apply notOwner
  refine ⟨j,?_⟩
  cases b <;> simp_all [Mixed]

theorem Prices.supply2 (cost : Prices r) (out : ¬Owner r i) (b : Bool) :
    2 ≤ (members (Pure r b)).length := by
  obtain ⟨j,k,c,d,ne⟩ := cost.two i b
  have q := cost.solo out c
  have t := cost.solo out d
  apply subset_size (P:=Pure r b) (l:=[j,k]) (by simp [ne])
  simp [q,t]

theorem Prices.supply3 (cost : Prices r) (out : ¬Owner r i) (a : Pure r b i) :
    3 ≤ (members (Pure r b)).length := by
  obtain ⟨j,k,c,d,ne⟩ := cost.two i b
  have q := cost.solo out c
  have t := cost.solo out d
  have ij : i ≠ j := fun h => cost.outside i b (h.symm ▸ c)
  have ik : i ≠ k := fun h => cost.outside i b (h.symm ▸ d)
  apply subset_size (P:=Pure r b) (l:=[i,j,k]) (by simp [ij,ik,ne])
  simp [q,t,a]

def Shared (r : Risks) (j : Voter) := ∃ i, Mixed r i j

theorem distinct_pure (r : Risks) :
    (members (Pure r false) ++ members (Pure r true)).Nodup := by
  rw [List.nodup_append]
  refine ⟨members_nodup _,members_nodup _,?_⟩
  simp only [contains,Pure]
  grind

theorem partition (r : Risks) :
    (members (Pure r false)).length + (members (Pure r true)).length +
      (members (Shared r)).length ≤ 7 := by
  have nd : ((members (Pure r false) ++ members (Pure r true)) ++ members (Shared r)).Nodup := by
    rw [List.nodup_append]
    refine ⟨distinct_pure _,members_nodup _,?_⟩
    simp only [List.mem_append,contains,Pure,Shared,Mixed]
    grind
  simpa [Nat.add_assoc] using limit nd

theorem Prices.unique (cost : Prices r) (a : Mixed r i j) (b : Mixed r k j) : i = k := by
  exact cost.exclusive a.1 b.2

theorem Prices.extra (cost : Prices r) (a : Mixed r i j) (c : Mixed r i k)
    (ne : j ≠ k) : (members (Owner r)).length + 1 ≤ (members (Shared r)).length := by
  classical
  have choose (m : Voter) : ∃ v, Owner r m → Mixed r m v ∧ v ≠ j := by
    by_cases own : Owner r m
    · by_cases eq : m = i
      · subst m
        exact ⟨k, fun _ => ⟨c,Ne.symm ne⟩⟩
      obtain ⟨u,q⟩ := own
      exact ⟨u,fun _ => ⟨q,fun e => eq (cost.unique (e ▸ q) a)⟩⟩
    exact ⟨j,fun h => (own h).elim⟩
  let f := fun m => Classical.choose (choose m)
  have valid (m) (o : Owner r m) : Mixed r m (f m) ∧ f m ≠ j :=
    Classical.choose_spec (choose m) o
  let l := members (Owner r)
  have nd : (j :: l.map f).Nodup := by
    rw [List.nodup_cons]
    constructor
    · intro y
      obtain ⟨m,h,z⟩ := List.mem_map.mp y
      exact (valid m (contains.mp h)).2 z
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (members_nodup (Owner r))
    intro u v left right different same
    have w := (valid u (contains.mp left)).1
    rw [same] at w
    exact different (cost.unique w (valid v (contains.mp right)).1)
  have inc : ∀ u ∈ j :: l.map f, Shared r u := by
    intro u mem
    rcases List.mem_cons.mp mem with eq|z
    · exact ⟨i,eq.symm ▸ a⟩
    obtain ⟨v,t,rfl⟩ := List.mem_map.mp z
    exact ⟨v,(valid v (contains.mp t)).1⟩
  simpa [l] using subset_size nd inc

/-- No one can have two drivers each able to force either bit. -/
theorem Prices.atMostOne (cost : Prices r) (a : Mixed r i j) (c : Mixed r i k) : j = k := by
  apply Classical.byContradiction
  intro ne
  have plus := cost.extra a c ne
  have bound := partition r
  obtain ⟨u, q⟩ := ordinary (show (members (Owner r)).length < 7 by omega)
  have f := cost.supply2 q false
  have t := cost.supply2 q true
  have one : (members (Owner r)).length ≤ 1 := by
    obtain ⟨v,z,h⟩ := exists_extra (distinct_pure r)
      (P:=Owner r) (by rw [List.length_append]; omega)
    rw [List.mem_append,contains,contains] at z
    rcases z with z|z <;> have := cost.supply3 h z <;> omega
  have both (b : Bool) : 3 ≤ (members (Pure r b)).length := by
    have two := cost.supply2 q b
    obtain ⟨v,z,h⟩ := exists_extra (members_nodup (Pure r b)) (P:=Owner r) (by omega)
    exact cost.supply3 h (contains.mp z)
  have ofalse := both false
  have otrue := both true
  have start := subset_size (P:=Owner r) (l:=[i]) (by simp) (by simp; exact ⟨j,a⟩)
  simp only [List.length_cons,List.length_nil] at start
  omega

end Net

end Pinwheel.Collective.Seven.Record
