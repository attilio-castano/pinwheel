import Pinwheel.Collective.FlowLane

/-! The precise directed obstruction when two independent trains occupy the same slots. -/
namespace Pinwheel.Collective.Flow.Lane

open Duplex
open Share (Day Place event bus Reads overlay)

variable {ι κ : Type} {g : List ι} {h : List κ}
  {p : States ι} {q : States κ}
  {s : Phase} {a b c k d fine : Bool}

def Clear (s : Phase) (a b c : Bool) :=
  s = .a5 → a = false → c = false → b = false

def Safe (g : List ι) (h : List κ) (p : States ι) (q : States κ)
    (x : Turn ι) (y : Turn κ) :=
  ∀ i, Clear (p i) (any g (forget p) x.2.speakers) (any h (forget q) y.2.speakers) x.1

def day (x : Turn ι) (y : Turn κ) : Day ι κ Unit Unit :=
  ⟨fun _ => slot false x.1 x.2,fun _ => slot true y.1 y.2,
    fun _ => ⟨true,false⟩,fun _ => ⟨false,true⟩,⟨x.1,y.1⟩⟩

theorem first (z : member false s) :
    Share.project fine (update s ⟨a,b⟩ ⟨c,k⟩ (pulseAt false d)) =
      Share.project fine (update s (pulseAt false a) (markAt false c) (pulseAt false d)) ↔
    Clear s a b c := by
  cases s <;> grind [member,Share.project,pulseAt,markAt,update,Clear,reduce]

theorem second (z : member true s) :
    update s ⟨a,b⟩ ⟨c,k⟩ (pulseAt true d) =
      update s (pulseAt true b) (markAt true k) (pulseAt true d) := by
  cases s <;> grind [member,pulseAt,markAt,update]

theorem local_test {x : Turn ι} {y : Turn κ} (l : aligned false p) (r : aligned true q) :
    (day x y).valid fine g h (fun _ => p) (fun _ => q) ↔ Safe g h p q x y := by
  rw [Day.valid,Share.exact_test]
  simp only [day,event,Share.Event.safe,local_vote,listener,Safe]
  simp [Reads,overlay,pulseAt]
  constructor
  · exact fun z i => (first (l i)).mp (z.1 i)
  intro z
  exact ⟨fun i => (first (l i)).mpr (z i),fun i => congrArg (Share.project fine) (second (r i))⟩

def Avoid (g : List ι) (h : List κ) (p : States ι) (q : States κ) :
    List (Turn ι) → List (Turn κ) → Prop
  | [], [] => True
  | x::xs, y::ys => Safe g h p q x y ∧
    Avoid g h (next g (slot false x.1 x.2) p) (next h (slot true y.1 y.2) q) xs ys
  | _, _ => False

variable {xs : List (Turn ι)} {ys : List (Turn κ)}

theorem rule (e : xs.length = ys.length) (l : aligned false p) (r : aligned true q) :
    Place fine g h (fun _ => p) (fun _ => q) (xs.zipWith day ys) ↔ Avoid g h p q xs ys := by
  induction xs generalizing ys p q <;> cases ys <;> simp only [List.length_cons,List.length_nil] at e
  · exact Iff.rfl
  · contradiction
  · contradiction
  rename_i x xs ih y ys
  rw [List.zipWith_cons_cons,Place,Avoid,local_test l r]
  exact and_congr_right fun _ => ih (Nat.succ.inj e) (step l) (step r)

def pair (x : Turn ι) (y : Turn κ) := (day x y).emit () ()

theorem result (e : xs.length = ys.length) (l : aligned false p) (r : aligned true q)
    (ok : Avoid g h p q xs ys) :
    Share.Outputs fine (play g p (send false xs)) (play h q (send true ys))
      (play (bus g h) (Sum.elim p q) (xs.zipWith pair ys)) := by
  have a := Share.outputs ((rule (fine:=fine) e l r).mpr ok) () ()
  suffices p1 : (xs.zipWith day ys).map (fun d => d.a ()) = send false xs by
    suffices p2 : (xs.zipWith day ys).map (fun d => d.b ()) = send true ys by
      rw [p1,p2] at a
      rw [List.map_zipWith] at a
      exact a
    clear a ok
    induction xs generalizing ys <;> cases ys <;> simp_all [send,day,List.zipWith]
  clear a ok
  induction xs generalizing ys <;> cases ys <;> simp_all [send,day,List.zipWith]

def permanent (v : Vote ι) : Turn ι := (true,v)
def together (v : Vote ι) (u : Vote κ) := Share.pair (issue false false v) (issue true false u) full

variable {vs : List (Vote ι)} {us : List (Vote κ)}

theorem clear (e : vs.length = us.length) :
    Avoid g h p q (vs.map permanent) (us.map permanent) := by
  induction vs generalizing p q us <;> cases us <;> simp at e
  · exact trivial
  rename_i v vs ih u us
  exact ⟨fun _ _ _ f => by contradiction,ih e⟩

theorem direct (e : vs.length = us.length) (l : aligned false p) (r : aligned true q) :
    Share.Outputs true (play g p (batch false false vs)) (play h q (batch true false us))
      (play (bus g h) (Sum.elim p q) (vs.zipWith together us)) := by
  have a := result (fine:=true) (by simpa) l r (clear (g:=g) (h:=h) e)
  simp only [send,List.map_map,permanent,Function.comp_def,kept,List.zipWith_map] at a
  exact a

end Pinwheel.Collective.Flow.Lane
