import Pinwheel.Collective.FlowSharedStep

/-! Compute each schedule alone, then solve locally. Follow the installed joint word. -/
namespace Pinwheel.Collective.Flow.Share

open Duplex

variable {ι κ X Y : Type} {fine : Bool} {s : States ι} {t : States κ}
  {p : States (ι ⊕ κ)} {g : List ι} {h : List κ} {l : X → States ι} {r : Y → States κ}
  {x : X} {y : Y}

structure Day (ι κ X Y : Type) where
  a : X → Action ι
  b : Y → Action κ
  readA : X → Pair
  readB : Y → Pair
  keep : Pair

def Day.emit (d : Day ι κ X Y) (x : X) (y : Y) := pair (d.a x) (d.b y) d.keep

def Day.advanceA (d : Day ι κ X Y) (g : List ι) (l : X → States ι) :=
  fun x => next g (d.a x) (l x)

def Day.advanceB (d : Day ι κ X Y) (h : List κ) (r : Y → States κ) :=
  fun y => next h (d.b y) (r y)

def Day.valid (d : Day ι κ X Y) (fine : Bool) (g : List ι) (h : List κ)
    (l : X → States ι) (r : Y → States κ) :=
  Test fine (fun x => event g (l x) (d.a x) (d.readA x))
    (fun y => event h (r y) (d.b y) (d.readB y)) d.keep

def Place (fine : Bool) (g : List ι) (h : List κ) (l : X → States ι) (r : Y → States κ) :
    List (Day ι κ X Y) → Prop
  | [] => True
  | d::w => d.valid fine g h l r ∧ Place fine g h (d.advanceA g l) (d.advanceB h r) w

def Preserved (fine : Bool) (g : List ι) (h : List κ) (x : X) (y : Y)
    (s : States ι) (t : States κ) (p : States (ι ⊕ κ)) :
    List (Day ι κ X Y) → Prop
  | [] => True
  | d::w => Intact fine g h s t p (d.a x) (d.b y) (d.readA x) (d.readB y) d.keep ∧
      Preserved fine g h x y (next g (d.a x) s) (next h (d.b y) t)
        (next (bus g h) (d.emit x y) p) w

variable {w : List (Day ι κ X Y)} {m : X → Y → States (ι ⊕ κ)}

theorem placement (a : ∀ x y, Tracks fine (m x y) (l x) (r y)) :
    Place fine g h l r w ↔ ∀ x y, Preserved fine g h x y (l x) (r y) (m x y) w := by
  induction w generalizing l r m
  · simp [Place,Preserved]
  rename_i d w ih
  have first : d.valid fine g h l r ↔ ∀ x y,
      Intact fine g h (l x) (r y) (m x y) (d.a x) (d.b y) (d.readA x) (d.readB y) d.keep := by
    simp only [Day.valid,exact_test,shared (a _ _)]
    rfl
  simp only [Place,first,Preserved,forall_and]
  apply and_congr_right
  intro f
  exact ih (m:=fun x y => next (bus g h) (d.emit x y) (m x y))
    (fun x y => (f x y).2.2)

theorem independent :
    Place fine g h l r w ↔ ∀ x y,
      Preserved fine g h x y (l x) (r y) (Sum.elim (l x) (r y)) w :=
  placement fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩

structure Outputs (fine : Bool) (u : Summary ι) (v : Summary κ)
    (o : Summary (ι ⊕ κ)) : Prop where
  finish : Tracks fine o.finish u.finish v.finish
  publicLine : o.words = List.zipWith overlay u.words v.words
  offersA : ∀ i, o.relayHits (.inl i) = u.relayHits i
  offersB : ∀ j, o.relayHits (.inr j) = v.relayHits j
  waitsA : ∀ i, o.detectorHits (.inl i) = u.detectorHits i
  waitsB : ∀ j, o.detectorHits (.inr j) = v.detectorHits j

theorem paid (a : Tracks fine p s t) (ok : Preserved fine g h x y s t p w) :
    Outputs fine (play g s (w.map fun d => d.a x)) (play h t (w.map fun d => d.b y))
      (play (bus g h) p (w.map fun d => d.emit x y)) := by
  induction w generalizing p s t
  · exact ⟨a,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  rename_i d w ih
  obtain ⟨u,v⟩ := ok
  have b := u.2.2
  obtain ⟨e,l,oa,ob,wa,wb⟩ := ih (p:=next (bus g h) (d.emit x y) p) b v
  refine ⟨e,?_,?_,?_,?_,?_⟩
  · simp only [List.map_cons,play,List.zipWith_cons_cons,l]
    rw [Day.emit,a.vote]
  · intro i; simp only [List.map_cons,play,payR,oa]
    rw [Day.emit,a.left]
  · intro j; simp only [List.map_cons,play,payR,ob]
    rw [Day.emit,a.right]
  · intro i; simp only [List.map_cons,play,payD,wa]
    rw [Day.emit,project_off (b.1 i)]
  intro j; simp only [List.map_cons,play,payD,wb]
  rw [Day.emit,project_off (b.2 j)]

theorem outputs (a : Place fine g h l r w) (x : X) (y : Y) :
    Outputs fine (play g (l x) (w.map fun d => d.a x)) (play h (r y) (w.map fun d => d.b y))
      (play (bus g h) (Sum.elim (l x) (r y)) (w.map fun d => d.emit x y)) := by
  exact paid ⟨fun _ => rfl,fun _ => rfl⟩ (independent.mp a x y)

end Pinwheel.Collective.Flow.Share
