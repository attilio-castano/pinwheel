import Pinwheel.Collective.QueryProbe

/-! Readers may compute an arbitrary function of their observations. If they
always recover the answer, they can also recover the reduced summary. -/
namespace Pinwheel.Collective.Query

open Classical Pooling

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}
variable {x y z : Chart f k m}
variable {u v : Chart f k m → Prop} {e : Chart f k m → I → Nat} {r t : Nat}

def gather (u : Chart f k m → Prop) :=
  trim f (fun i b => ∀ x, u x → x.ask i b) (fun i b a => ∀ x, u x → x.grant i b a)

def Decodes (e : Chart f k m → I → Nat) :=
  ∀ u v, (∃ x, u x) → (∃ y, v y) → Read e u = Read e v → answer (gather u) = answer (gather v)

def Shared (e : Chart f k m → I → Nat) :=
  ∀ x y i, e (meet x y) i = min (e x i) (e y i)

def Budget (f : Rows n → A) (k m t r : Nat) (share : Bool) :=
  ∃ (I : Type) (e : Chart f k m → I → Nat), Crossing.Few (fun _ : I => True) r ∧
    Levels e t ∧ Decodes e ∧ (share → Shared e)

theorem gather.bound : below x (gather u) ↔ Below below u x := by
  rw [gather,trim.bound]
  unfold Below below
  grind

theorem eqByTests (all : ∀ z, below z x ↔ below z y) : x = y := by
  exact below.anti ((all x).mp (below.refl x)) ((all y).mpr (below.refl y))

theorem gather.add (u : Chart f k m → Prop) (x : Chart f k m) :
    gather (admit u x) = meet (gather u) x := by
  apply eqByTests
  intro z
  rw [gather.bound,meet.glb,gather.bound]
  simp [Below,admit,or_imp,forall_and]

theorem Decodes.exact (ok : Decodes e) (eq : Read e u = Read e v) : gather u = gather v := by
  apply Same.eq
  intro z
  rw [← gather.add,← gather.add]
  apply ok _ _ ⟨z,Or.inr rfl⟩ ⟨z,Or.inr rfl⟩
  funext i a
  have w := congrFun (congrFun eq i) a
  simp [Read,admit,or_imp,forall_and] at w ⊢
  simp [w]

theorem enough (emb : Embeds e below) : Decodes e := by
  intro u v _ _ eq
  apply congrArg answer
  apply eqByTests
  intro z
  have descend (u : Chart f k m → Prop) : below z (gather u) ↔ ∀ i, Read e u i (e z i) :=
    gather.bound.trans ⟨fun lo i y mem => (emb _ _).mp (lo y mem) i,
      fun bits y mem => (emb _ _).mpr fun i => bits i y mem⟩
  rw [descend,descend,eq]

theorem gather.single (x : Chart f k m) : gather (fun y => y = x) = x := by
  apply eqByTests
  intro z
  simp [gather.bound,Below]

theorem Decodes.inj (ok : Decodes e) : Function.Injective e := by
  intro x y eq
  have one : Read e (fun z => z = x) = Read e (fun z => z = y) := by
    funext l j
    simp [Read,eq]
  simpa only [gather.single] using ok.exact one

theorem Shared.embed (sh : Shared e) (ok : Decodes e) : Embeds e below := by
  intro x y
  constructor
  · intro sub l
    have eq := (meet.left x y).anti (meet.glb.mpr ⟨below.refl x,sub⟩)
    have h := sh x y l
    rw [eq] at h
    omega
  intro low
  have eq : meet x y = x := by
    apply ok.inj
    funext l
    rw [sh,Nat.min_eq_left (low l)]
  exact eq ▸ meet.right x y

theorem gather.raw {X : Type} (p : X → Prop) (d : X → Demand n k)
    (a : X → Offers n k m) (f : Rows n → A) :
    gather (fun y => ∃ z, p z ∧ trim f (d z) (a z) = y) =
    trim f (fun i b => ∀ z, p z → d z i b) (fun i b v => ∀ z, p z → a z i b v) := by
  apply eqByTests
  intro z
  rw [gather.bound,trim.bound]
  have h : Below below (fun y => ∃ w, p w ∧ trim f (d w) (a w) = y) z ↔
      ∀ w, p w → below z (trim f (d w) (a w)) := by
    constructor
    · exact fun lo w mem => lo _ ⟨w,mem,rfl⟩
    rintro lo y ⟨w,mem,rfl⟩
    exact lo w mem
  rw [h]
  simp only [trim.bound]
  grind

end Pinwheel.Collective.Query
