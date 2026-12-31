import Pinwheel.Collective.FiveLanguage
import Pinwheel.Collective.ColorsRoute
import Pinwheel.Collective.RetryOwners

/-! Compile a whole table of commands, one row per supply set.
The two base charges must be the same for the whole table. -/
namespace Pinwheel.Collective.Five

open Colors

open Feedback

variable {n : Nat} {x y : SetOf n} {c : Int} {w : Word n}
variable {f g : Op} {a b : Fee} {h j : SetOf n → Op} {p q : SetOf n → Fee}

def Program (h : SetOf n → Op) (p : SetOf n → Fee) :=
  ∃ (w : Word n) (base : Bool → Int), ∀ x, Pays (send w x) (h x) (p x) base

def Reversible (h : SetOf n → Op) := ∀ x, Function.Injective (h x)

def Common (p : SetOf n → Fee) (c : Int) := ∀ x, (p x).sum true = c

theorem Program.seq (u : Program h p) (v : Program j q) :
    Program (fun x => j x ∘ h x) (fun x => p x + (q x).via (h x)) := by
  obtain ⟨r,k,left⟩ := u
  obtain ⟨t,l,right⟩ := v
  refine ⟨r++t,fun s => k s + l s,fun x => ?_⟩
  rw [show send (r++t) x = send r x ++ send t x by simp [send]]
  exact (left x).seq (right x)

theorem choose (pair : Offers f g a b) (m : Flag n) :
    Program (fun x => if m.val x then f else g) (fun x => if m.val x then a else b) := by
  obtain ⟨l,r,z,le,lo,hi⟩ := pair
  refine ⟨pick m (Retry.invert r) (Retry.invert l),z,fun x => ?_⟩
  unfold send
  rw [selected (Retry.dual le)]
  cases s : m.val x
  · simpa [Retry.invert,Function.comp_def,s] using hi
  simpa [Retry.invert,Function.comp_def,s] using lo

theorem flat (lib : Index.Complete 24) (f : Op) (a : Fee) :
    Program (n := n) (fun _ => f) (fun _ => a) := by
  have pair : Offers f f a a := Choice.sufficient lib (by intro _ _; exact Int.le_refl _)
  simpa using choose pair (const (n := n) false)

theorem rearrange {r t : List Int} (p : r.Perm t) : r.sum = t.sum := by
  induction p
  · rfl
  · simp_all
  · simp only [List.sum_cons]; omega
  exact Eq.trans ‹_› ‹_›

theorem through (inj : Function.Injective f) (a : Fee) (s : Bool) :
    (a.via f).sum s = a.sum s := by
  have nd : ((List.finRange 5).map f).Nodup := List.Pairwise.map _
    (fun _ _ ne eq => ne (inj eq)) (List.nodup_finRange _)
  have same : ((List.finRange 5).map f).Perm (List.finRange 5) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro i
    obtain ⟨j,eq⟩ := Colors.onto (k := 5) (by decide) inj i
    exact ⟨fun _ => List.mem_finRange i, fun _ => List.mem_map.mpr ⟨j,List.mem_finRange _,eq⟩⟩
  have eq := rearrange (same.map (a s))
  rw [show List.finRange 5 = [0,1,2,3,4] by decide] at eq
  simp [Fee.sum] at eq ⊢
  omega

theorem correctAfter (old : Function.Injective f) (want : Function.Injective g)
    (a b : Fee) : ∃ (v : Op) (d : Fee), Function.Injective v ∧ v ∘ f = g ∧ a + d.via f = b ∧
      d.sum true = b.sum true - a.sum true := by
  obtain ⟨i,inj,left,_⟩ := Colors.inverse (k := 5) (by decide) old
  refine ⟨g ∘ i,(b-a).via i,want.comp inj,?_,?_,?_⟩
  · rw [show (g ∘ i) ∘ f = g ∘ (i ∘ f) by rfl,left,Function.comp_id]
  · ext s q
    have t : i (f q) = q := congrFun left q
    simp [t]
    omega
  rw [through inj,Fee.sum_sub]

theorem correctBefore (last : Function.Injective f) (want : Function.Injective g)
    (a b : Fee) : ∃ (v : Op) (d : Fee), Function.Injective v ∧ f ∘ v = g ∧ d + a.via v = b ∧
      d.sum true = b.sum true - a.sum true := by
  obtain ⟨i,inj,_,right⟩ := Colors.inverse (k := 5) (by decide) last
  refine ⟨i ∘ g,b - a.via (i ∘ g),inj.comp want,?_,?_,?_⟩
  · rw [show f ∘ (i ∘ g) = (f ∘ i) ∘ g by rfl,right,Function.id_comp]
  · ext s q
    simp
  rw [Fee.sum_sub,through (inj.comp want)]

end Pinwheel.Collective.Five
