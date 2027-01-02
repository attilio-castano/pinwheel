import Pinwheel.Collective.ElectionSlot

/-! A branch can start sending fields while another branch is still being refined. -/
namespace Pinwheel.Collective.Election

open Inhibit Radix

variable {ι : Type} {i j : ι} {g : Group ι} {s r : States ι}
  {c : Round ι} {xs ys : List (Round ι)} {t n k : Nat}

def keys (xs : List (Round ι)) := xs.map Round.key

def actual (g : Group ι) (s : States ι) (xs : List (Round ι)) :=
  play g s (xs.map packet)

/-- The public trace, evaluated on the priority masks only. A query
sees every remaining flag, independent of all previous query results. -/
def report (g : Group ι) (r : States ι) : List (Round ι) → List Bool
  | [] => []
  | c::xs => yes g (packet c) r :: report g (rest g r c.key) xs

structure Preserves (g : Group ι) (s r : States ι) (xs : List (Round ι)) : Prop where
  trace : (actual g s xs).words = report g r xs
  eligible : Agree g (actual g s xs).finish (run g r (keys xs)).finish
  relay : ∀ i ∈ g, (actual g s xs).relayHits i = (run g r (keys xs)).relayHits i
  detector : ∀ i ∈ g, (actual g s xs).detectorHits i = (run g r (keys xs)).detectorHits i

theorem aligned (g : Group ι) (s : States ι) : Agree g s s := by
  exact fun _ _ => rfl

theorem preserve (a : Agree g s r) (h : Active g r) (v : Valid g r xs) :
    Preserves g s r xs := by
  induction xs generalizing s r
  · exact ⟨rfl,a,fun _ _ => rfl,fun _ _ => rfl⟩
  rename_i c xs ih
  have b := a.step h v
  have f := ih b (h.step c.key) (v.tail h)
  refine ⟨?_,f.eligible,?_,?_⟩
  · change yes g (packet c) s :: (actual g (next g (packet c) s) xs).words = _
    have e : yes g (packet c) s = yes g (packet c) r := by
      apply Bool.eq_iff_iff.mpr
      rw [a.says,(aligned g r).says]
    rw [report,e,f.trace]
  · intro i hi
    exact @congr Nat Nat _ _ _ _ (congrArg Nat.add (congrArg (fun z : Bool => (!z).toNat) (a i hi))) (f.relay i hi)
  · intro i hi
    exact @congr Nat Nat _ _ _ _ (congrArg Nat.add (congrArg Bool.toNat (b i hi))) (f.detector i hi)

theorem query (v : Valid g s (c::xs)) (hi : i ∈ g) (li : Live s i)
    (e : c.field i = true) :
    (actual g s (c::xs)).words.head? = some true ↔ ∃ j ∈ g, Live s j ∧ c.flag j = true := by
  change some (yes g (packet c) s) = some true ↔ _
  rw [Option.some.injEq,field (aligned _ _) v hi li e]

theorem survivors (h : Active g s) (v : Valid g s xs) (hi : i ∈ g) :
    Live (actual g s xs).finish i ↔
      Live s i ∧ score (keys xs) i = best g s (keys xs) := by
  rw [← tied h hi]
  exact (preserve (aligned _ _) h v).eligible.live hi

end Pinwheel.Collective.Election
