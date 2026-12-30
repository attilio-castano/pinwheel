import Pinwheel.Collective.QueryRead
import Pinwheel.Collective.PoolingAttain

/-! Every question depending on all rows contains the order of the original
existence problem. Transfer even nonmonotone codes and rigidity. -/
namespace Pinwheel.Collective.Query

open Classical Pooling

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}
variable {x y z : Chart f k m}
variable {u v : Chart f k m → Prop} {e : Chart f k m → I → Nat} {r t : Nat}

def Essential (f : Rows n → A) := ∀ i, matters f (fun _ => True) i

def lift (f : Rows n → A) (p : Plan n k m) := trim f p.ask p.grant

def onPlans (e : Chart f k m → I → Nat) := fun p => e (lift f p)

def image (f : Rows n → A) (U : Plan n k m → Prop) :=
  fun x => ∃ p, U p ∧ lift f p = x

variable {p₁ p₂ : Plan n k m} {U V : Plan n k m → Prop}

theorem Essential.keep (all : Essential f) (h : p₁.ask i b) : matters f (live p₁.ask) i := by
  exact matters.mono f (fun j _ => p₁.live h j) _ (all i)

theorem Essential.reflect (all : Essential f) :
    below (lift f p₁) (lift f p₂) ↔ incl p₁ p₂ := by
  rw [lift,lift,trim.bound]
  constructor
  · rintro ⟨d,u⟩
    exact ⟨fun i b v => d i b ⟨all.keep v,v⟩,
      fun i b a v => u i b a ⟨all.keep (p₁.includes v),p₁.includes v,v⟩⟩
  exact fun h => ⟨fun i b v => h.1 i b v.2,fun i b a v => h.2 i b a v.2.2⟩

theorem Essential.bounds (all : Essential f) :
    Below incl U p₁ ↔ below (lift f p₁) (gather (image f U)) := by
  rw [gather.bound]
  constructor
  · rintro lower _ ⟨q,h,rfl⟩
    exact all.reflect.mpr (lower _ h)
  exact fun lower q h => all.reflect.mp (lower _ ⟨q,h,rfl⟩)

theorem image.read (U : Plan n k m → Prop) : Read e (image f U) = Read (onPlans e) U := by
  funext l a
  apply propext
  constructor
  · exact fun h q mem => h _ ⟨q,mem,rfl⟩
  rintro h _ ⟨q,mem,rfl⟩
  exact h _ mem

theorem Decodes.transfer (ok : Decodes e) (all : Essential f) :
    Enough (onPlans e) incl accepts := by
  intro U V _ _ same a b l r
  have eq : Read e (image f U) = Read e (image f V) := by rw [image.read,image.read,same]
  have both (x : Plan n k m) : Below incl U x ↔ Below incl V x := by
    rw [all.bounds,all.bounds,ok.exact eq]
  rw [incl.anti (r.2 _ ((both _).mp l.1)) (l.2 _ ((both _).mpr r.1))]

theorem Budget.transfer (ok : Budget f k m t r false) (all : Essential f) :
    Cost n k m t r false := by
  obtain ⟨J,c,cap,lim,yes,_⟩ := ok
  exact ⟨J,onPlans c,cap,fun _ _ => lim _ _,yes.transfer all,by simp⟩

theorem Decodes.full (ok : Decodes e) (all : Essential f) (three : 3 ≤ k)
    (w : I → Nat) (range : ∀ x l, e x l ≤ w l)
    (cap : Crossing.Few (fun _ : Mark w => True) (n*k*(m+1))) :
    Crossing.Many (livePair (onPlans e)) ((2^m+1)^(n*k)) := by
  have h : Bounded (onPlans e) w := fun _ _ => range _ _
  exact h.observations three (ok.transfer all) cap

theorem Decodes.binary (ok : Decodes e) (all : Essential f) (three : 3 ≤ k)
    (lim : Levels e 2) (cap : Crossing.Few (fun _ : I => True) (n*k*(m+1))) :
    Crossing.Many (livePair (onPlans e)) ((2^m+1)^(n*k)) := by
  exact observations three cap (fun _ _ => lim _ _) (ok.transfer all)

end Pinwheel.Collective.Query
