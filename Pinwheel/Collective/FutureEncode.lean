import Pinwheel.Collective.FutureChain

/-! Read a coordinate by letting the last true mark determine the
time. Meet preserves this value because marks lie on one chain. -/
namespace Pinwheel.Collective.Future

open Classical Pooling
variable {A I : Type} {n k : Nat}
variable {L : Order A} {a b x y z : A} {f : A → Prop}
variable {P : Packing L I k} {j : Point L} {i : I}

def Active (P : Packing L I k) (x : A) (i : I) (t : Nat) :=
  t = 0 ∨ ∃ j, P.pin j = i ∧ t ≤ P.mark j ∧ L.le j.val x

noncomputable def encode (P : Packing L I k) (x : A) (i : I) :=
  (attain (Active P x i) (Or.inl rfl) k).choose

theorem peak (P : Packing L I k) (x : A) (i : I) :
    Peak (Active P x i) k (encode P x i) := by
  exact (attain (Active P x i) (Or.inl rfl) k).choose_spec

theorem encode.cut : n ≤ encode P x i ↔ Active P x i n := by
  have high := peak P x i
  constructor
  · intro le
    rcases high.2.1 with zero|⟨j,eq,lt,low⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨j,eq,Nat.le_trans le lt,low⟩
  intro ok
  apply high.2.2 _ _ ok
  rcases ok with rfl|⟨j,_,le,_⟩
  · exact Nat.zero_le _
  exact Nat.le_trans le (P.bound _)

theorem encode.test : P.mark j ≤ encode P x (P.pin j) ↔ L.le j.val x := by
  rw [cut]
  refine ⟨?_,fun low => Or.inr ⟨j,rfl,Nat.le_refl _,low⟩⟩
  rintro (eq|⟨v,same,le,h⟩)
  · exact False.elim ((Nat.ne_of_gt (P.pos j)) eq)
  exact L.trans (P.chain _ _ same.symm le) h

theorem encode.order (P : Packing L I k) : Embeds (encode P) L.le := by
  intro x y
  constructor
  · intro le i
    apply cut.mpr
    rcases (peak P x i).2.1 with z|⟨j,h,lt,sub⟩
    · exact Or.inl z
    exact Or.inr ⟨j,h,lt,L.trans sub le⟩
  intro code
  apply byContradiction
  intro fail
  obtain ⟨a,left,right,edge⟩ := expose fail
  let j : Point L := ⟨a,_,edge⟩
  exact right ((test (j := j) (P := P)).mp (Nat.le_trans
    ((test (j := j)).mpr left) (code (P.pin j))))

theorem encode.canonical (P : Packing L I k) : Canonical L (encode P) k := by
  refine ⟨fun x i => Nat.lt_succ_of_le (peak P x i).1,order P,?_⟩
  intro x y i
  apply Nat.le_antisymm
  · exact Nat.le_min.mpr ⟨((order P _ _).mp (L.left _ _) i),((order P _ _).mp (L.right _ _) i)⟩
  apply cut.mpr
  have a := cut.mp (Nat.min_le_left (encode P x i) (encode P y i))
  have b := cut.mp (Nat.min_le_right (encode P x i) (encode P y i))
  rcases a with z|⟨u,ui,lo,ux⟩
  · exact Or.inl z
  rcases b with z|⟨v,vi,le,vy⟩
  · exact Or.inl z
  right
  rcases Nat.le_total (P.mark u) (P.mark v) with uv|vu
  · exact ⟨u,ui,lo,L.glb.mpr ⟨ux,L.trans (P.chain _ _ (ui.trans vi.symm) uv) vy⟩⟩
  exact ⟨v,vi,le,L.glb.mpr ⟨L.trans (P.chain _ _ (vi.trans ui.symm) vu) ux,vy⟩⟩

theorem canonical :
    (∃ e : A → I → Nat, Canonical L e k) ↔ Nonempty (Packing L I k) := by
  exact ⟨fun ⟨_,c⟩ => c.pack,fun ⟨p⟩ => ⟨_,encode.canonical p⟩⟩

end Pinwheel.Collective.Future
