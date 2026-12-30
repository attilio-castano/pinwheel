import Pinwheel.Collective.PoolingRigid

/-! After relabelling, even the private words of a non-monotone
code become the original tables when irrelevant flags are removed. -/
namespace Pinwheel.Collective.Pooling

open Classical

variable {A I : Type}
variable {le : A → A → Prop} {meet : A → A → A} {yes : A → Prop}
variable {a b : A} {p q : A → Prop} {e : A → I → Nat}

variable {d : A → I → Nat}

theorem Reduced.readOne (r : Reduced le meet yes) (ok : Enough e le yes)
    (low : Floor e le d) (fits : ∀ i, d a i ≤ e b i) : le a b := by
  have eq : Read e (above le a) = Read e (Pooling.admit (above le a) b) := by
    funext i v
    apply propext
    constructor
    · rintro on x (up|rfl)
      · exact on x up
      exact Nat.le_trans ((low a i _).mpr on) (fits i)
    exact fun on x up => on x (Or.inl up)
  have same := r.faithful ok eq (r.cone a) (r.admit (r.cone a) b)
  exact same.symm ▸ r.right a b

section Plans

variable {n k m : Nat}
variable {g : Key n k m → I} {c h : Plan n k m → I → Nat}
variable {x : Plan n k m} {i : Fin n} {b : Fin k} {o : Fin m}

def Recover (c : Plan n k m → I → Nat) (g : Key n k m → I) :=
  ∀ x, tidy (fun i b => 1 ≤ c x (g (i,b,none)))
    (fun i b a => 1 ≤ c x (g (i,b,some a))) = x

theorem raw.fit {w : I → Nat} (all : Function.Surjective g) (flags : RawAt h g) :
    (∀ l, h x l ≤ w l) ↔ incl x
      (tidy (fun i b => 1 ≤ w (g (i,b,none))) (fun i b a => 1 ≤ w (g (i,b,some a)))) := by
  rw [tidy.bound]
  have test (u : Key n k m) : h x (g u) ≤ w (g u) ↔ (has x u → 1 ≤ w (g u)) := by
    rw [flags]
    unfold raw bit
    split <;> simp_all
  constructor
  · exact fun bd => ⟨fun i b => (test (i,b,none)).mp (bd _),fun i b a => (test (i,b,some a)).mp (bd _)⟩
  intro sub l
  obtain ⟨⟨i,b,_|a⟩,rfl⟩ := all l
  · exact (test _).mpr (sub.1 i b)
  exact (test _).mpr (sub.2 i b a)

theorem RawAt.recover (flags : RawAt h g) (all : Function.Surjective g)
    (ok : Enough c incl accepts) (low : Floor c incl h) : Recover c g := by
  intro x
  apply incl.anti
  · apply reduced.readOne ok low
    exact (raw.fit all flags).mpr (incl.refl _)
  exact (raw.fit all flags).mp (fun l => (low x l _).mp (Nat.le_refl _) x (incl.refl _))

theorem recover (three : 3 ≤ k) (size : Crossing.Few (fun _ : I => True) (n*k*(m+1)))
    (cap : Levels c 2) (ok : Enough c incl accepts) :
    ∃ g : Key n k m → I, Function.Injective g ∧ Function.Surjective g ∧ Recover c g := by
  obtain ⟨d,low⟩ := reduced.floor c
  have tight : Tight d := ⟨size,fun x l => Nat.lt_of_le_of_lt
    ((low x l _).mp (Nat.le_refl _) x (incl.refl _)) (cap x l),reduced.force ok low⟩
  obtain ⟨f,inj,all,flags⟩ := tight.rigid three
  exact ⟨f,inj,all,flags.recover all ok low⟩

theorem Recover.bounds (h : Recover c g) (p : Plan n k m → Prop) (x : Plan n k m) :
    Below incl p x ↔
      (∀ i b, x.ask i b → Read c p (g (i,b,none)) 1) ∧
      (∀ i b a, x.grant i b a → Read c p (g (i,b,some a)) 1) := by
  have equiv (y : Plan n k m) := tidy.bound (x := x)
    (fun i b => 1 ≤ c y (g (i,b,none))) (fun i b a => 1 ≤ c y (g (i,b,some a)))
  have all (y : Plan n k m) := (congrArg (incl x) (h y)).symm.trans (propext (equiv y))
  constructor
  · intro low
    exact ⟨fun i b yes y mem => ((all y).mp (low y mem)).1 i b yes,
      fun i b a yes y mem => ((all y).mp (low y mem)).2 i b a yes⟩
  rintro ⟨asks,grants⟩ y mem
  exact (all y).mpr ⟨fun i b yes => asks i b yes y mem,fun i b a yes => grants i b a yes y mem⟩

theorem Recover.enough (h : Recover c g) : Enough c incl accepts := by
  intro p q _ _ eq u v left right
  have both (x : Plan n k m) : Below incl p x ↔ Below incl q x := by rw [h.bounds,h.bounds,eq]
  rw [incl.anti (right.2 _ ((both u).mp left.1)) (left.2 _ ((both v).mpr right.1))]

theorem iffRecover (three : 3 ≤ k) (size : Crossing.Few (fun _ : I => True) (n*k*(m+1)))
    (cap : Levels c 2) : Enough c incl accepts ↔
      ∃ g : Key n k m → I, Function.Injective g ∧ Function.Surjective g ∧ Recover c g := by
  refine ⟨recover three size cap,?_⟩
  rintro ⟨g,_,_,h⟩
  exact h.enough

theorem Recover.demand (r : Recover c g) (active : Active x.ask) :
    1 ≤ c x (g (i,b,none)) ↔ x.ask i b := by
  have all : Active (fun i b => 1 ≤ c x (g (i,b,none))) := by
    intro j
    obtain ⟨v,on⟩ := active j
    exact ⟨v,(congrArg (fun y : Plan n k m => y.ask j v) (r x)).mpr on |>.2⟩
  have eq := congrArg (fun y : Plan n k m => y.ask i b) (r x)
  exact ⟨fun yes => eq.mp ⟨all,yes⟩,fun yes => (eq.mpr yes).2⟩

theorem Recover.approval (r : Recover c g) (ask : x.ask i b) :
    1 ≤ c x (g (i,b,some o)) ↔ x.grant i b o := by
  have eq := congrArg (fun y : Plan n k m => y.grant i b o) (r x)
  have on := (congrArg (fun y : Plan n k m => y.ask i b) (r x)).mpr ask
  exact ⟨fun yes => eq.mp ⟨on.1,on.2,yes⟩,fun yes => (eq.mpr yes).2.2⟩

end Plans

end Pinwheel.Collective.Pooling
