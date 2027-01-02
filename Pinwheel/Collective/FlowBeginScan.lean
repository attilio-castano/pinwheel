import Pinwheel.Collective.FlowRestart

/-! Enter with a ready helper. Suppress its first A vote and let
it listen for objections. It can also announce a closed first date. -/
namespace Pinwheel.Collective.Flow.Silence

open Duplex
open Screen (Mask everybody nobody enroll seen)

variable {ι : Type} {g : List ι} {x m f : Mask ι} {p : Hold}
  {d : Date ι} {l : List (Date ι)} {w : List (Action (Option ι))}

def first (d : Date ι) := issue true false ⟨addSite d.object (!d.enabled),Option.isNone⟩

def beginScan (f : Mask ι) : List (Date ι) → List (Action (Option ι))
  | [] => [first (blank f),call f (blank f)]
  | d::l => first d :: scan f d.retain l

def fee (l : List (Date ι)) :=
  (!(l.head?.elim true Date.enabled)).toNat

def paid (n : Nat) (r : Receipt ι) := { r with relay := n+r.relay }

theorem barred :
    any (group g) (state x .ready) (addSite d.object (!d.enabled)) = !accepts g x d := by
  apply Bool.eq_iff_iff.mpr
  simp [any_iff,group,state,addSite,enroll,Screen.showAt,nobody,accepts,Screen.seen_iff]
  grind

theorem listen : step (group g) (first d) (state x .ready) =
    step (group g) (call m d) (state x .late) := by
  funext i
  rw [acts,first,change,barred]
  cases i
  · cases accepts g x d <;> rfl
  rename_i i
  simp [effect,state,free]

theorem sameCharge :
    observe g x .ready (first d::w) =
      paid (!d.enabled).toNat (observe g x .late (call m d::w)) := by
  have a : (answers (group g) (first d) (state x .ready)).left = false := by
    have z (u : Option ι) : (send (first d) (state x .ready) u == .left) = false := by
      simp [send,first,issue]; grind
    simp [answers,z]
  rw [observe,observe,run,run,listen (m:=m)]
  simp only [project,paid,List.map_cons,a,answer]
  cases e : d.enabled <;> simp [send,first,issue,state,call,free,addSite,e]

theorem start :
    observe g x .ready (beginScan f l) =
      paid (fee l) (observe g x .late (scan f m l)) := by
  cases l
  · rw [beginScan,scan,sameCharge (m:=m)]; rfl
  rw [beginScan,scan,sameCharge (m:=m)]
  rfl

theorem legal : Valid (beginScan f l) := by
  cases l
  · simp [Valid,beginScan,Legal,first,call,issue,full]
  rw [beginScan,valid_cons]
  exact ⟨.inl rfl,valid⟩

theorem slots : (beginScan f l).length = l.length+2 := by
  cases l
  · rfl
  rw [beginScan,List.length_cons,length,List.length_cons]

theorem relation :
    observe g x .ready (beginScan f l) =
      ⟨state (keep x (pick g x f l)) .early,
       List.replicate (index g x l+1) false ++ true::List.replicate (l.length-index g x l) false,
       fee l+1,l.length+1⟩ := by
  rw [start (m:=nobody),armed]
  rfl

theorem gives {j : Nat} (a : j ≤ l.length) :
    Listen.Gives (group g) (state x .ready) (beginScan f l)
      (state (keep x (pick g x f l)) .early) (j+1) (j == index g x l) .early := by
  have r := relation (g:=g) (x:=x) (f:=f) (l:=l)
  refine ⟨_,ordered_macro legal,congrArg Receipt.finish r,?_⟩
  have e := congrArg (fun t => t.bits[j+1]?) r
  simp only [observe,project, List.getElem?_map, position (show index g x l ≤ l.length from List.findIdx_le_length) a] at e
  exact Option.map_eq_some_iff.mp e

end Pinwheel.Collective.Flow.Silence
