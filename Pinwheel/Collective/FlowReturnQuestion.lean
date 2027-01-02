import Pinwheel.Collective.DuplexPolicy
import Pinwheel.Collective.FlowReturnMeasure

/-! Ask whether the incoming address belongs to an arbitrary fixed set. -/
namespace Pinwheel.Collective.Flow.Return

open Program.StreamingReady Pipeline Duplex
open Inhibit (Board)

variable {a t m k i j : Nat} {b : Board a Nat} {ext : Nat → Nat → Bool}
  {p : Program} {h : Execution a p} {mask : Nat → Pair}
  {xs ys : List Bool} {x y : Bool}

/-- Site 0 is real and proposes x. Site 1 exists only in the specification. -/
def button (y x : Bool) : Action Nat :=
  ⟨fun i => if i == 0 && x then .left else if i == 1 && y then .right else .silent,
   fun _ => Duplex.empty,Duplex.full⟩

def panel (xs : List Bool) := xs.map (button false)

def marked (xs : List Bool) (x : Bool) (ys : List Bool) :=
  panel xs ++ button true x :: panel ys

def bothAt (_ : Nat) := Duplex.full

theorem button_vote : vote [1,0] (button y x) initial = ⟨x,y⟩ := by
  cases x <;> cases y <;> rfl

theorem repeat_button : next [1,0] (button y x) initial = initial := by
  funext i
  rw [next,button_vote]
  simp [button,initial,update,Duplex.empty]

theorem panel_none : total bothAt t (play [1,0] initial (panel xs)).words = 0 := by
  induction xs generalizing t
  · rfl
  rename_i x xs ih
  simp only [panel,List.map_cons,play,button_vote,repeat_button,total]
  simp only [panel] at ih
  rw [ih]
  cases x <;> rfl

theorem marked_count :
    total bothAt t (play [1,0] initial (marked xs x ys)).words = x.toNat := by
  induction xs generalizing t
  · change total bothAt t (play [1,0] initial (button true x :: panel ys)).words = _
    rw [play]
    simp only [repeat_button,button_vote,total,panel_none]
    cases x <;> rfl
  rename_i v xs ih
  change total bothAt t (play [1,0] initial (button false v :: marked xs x ys)).words = _
  simp only [play,button_vote,repeat_button,total,ih]
  simp [meets,bothAt,Duplex.full]

theorem marked_at : oneAt 1 (m+xs.length) m (Duplex.close (marked xs x ys)) := by
  induction xs generalizing m
  · change InputAt 1 (m+0) m (button true x) ∧ oneAt 1 (m+0) (m+1) (Duplex.close (panel ys))
    refine ⟨⟨by simp [button],rfl,fun _ => ⟨rfl,rfl⟩⟩,unused.after ?_ (by omega)⟩
    intro a ha
    simp only [Duplex.close,panel,List.mem_append,List.mem_map,List.mem_singleton] at ha
    rcases ha with ⟨z,_,eq⟩|eq
    · subst a
      exact ⟨rfl,rfl⟩
    subst a
    exact ⟨rfl,rfl⟩
  rename_i v xs ih
  simp only [Duplex.close,marked,panel,List.map_cons,List.length_cons,List.cons_append,oneAt]
  refine ⟨⟨by simp [button],rfl,by omega⟩,?_⟩
  rw [show m+(xs.length+1)=m+1+xs.length by omega]
  exact ih

theorem joined_button {feed : Nat → Bool}
    (z : Joined b [0] t (button false x) feed) :
    Joined b [0] t (button true x) feed := by
  constructor
  · intro i key
    obtain rfl := List.mem_singleton.mp key
    exact z.relayY _ List.mem_cons_self
  intro i key
  obtain rfl := List.mem_singleton.mp key
  exact z.detectY _ List.mem_cons_self

theorem marked_wire
    (z : connected b [0] ext t m (Duplex.close (panel (xs ++ x :: ys)))) :
    connected b [0] ext t m (Duplex.close (marked xs x ys)) := by
  induction xs generalizing t m
  · simp only [panel,marked,Duplex.close,List.nil_append,List.map_nil,List.map_cons,
       List.cons_append,connected] at z ⊢
    exact ⟨joined_button z.1,z.2⟩
  rename_i v xs ih
  simp only [panel,marked,Duplex.close,List.cons_append,List.map_cons,connected] at z ⊢
  exact ⟨z.1,ih z.2⟩

theorem marked_read
    (z : readAt b [0] h ext mask t m (panel (xs ++ x :: ys))) :
    readAt b [0] h ext mask t m (marked xs x ys) := by
  induction xs generalizing t m
  · exact z
  rename_i v xs ih
  simp only [panel,marked,List.cons_append,List.map_cons,readAt] at z ⊢
  exact ⟨z.1,ih z.2⟩

theorem sameSize : (panel (xs ++ x :: ys)).length = (marked xs x ys).length := by
  simp [panel,marked]

theorem marked_edge
    (z : Installed b [0] ext t (panel (xs ++ x :: ys)))
    (measure : Reader b [0] h ext bothAt t (panel (xs ++ x :: ys)))
    (clear : Clear b [0] (Duplex.stop t (panel (xs ++ x :: ys)).length)
      (panel (xs ++ x :: ys)).length)
    (still : Still b [0] (Duplex.stop t (panel (xs ++ x :: ys)).length)
      (panel (xs ++ x :: ys)).length)
    (selected : Delivers ext xs.length) :
    x.toNat ≤ (panel (xs ++ x :: ys)).length ∧
      Cadence.Edge h (t+2) (stamp t (panel (xs ++ x :: ys)).length x.toNat) := by
  have fixed : Installed b [0] ext t (marked xs x ys) :=
    ⟨sameSize ▸ z.relays,sameSize ▸ z.detectors,marked_wire z.wires⟩
  have q : Reader b [0] h ext bothAt t (marked xs x ys) :=
    ⟨sameSize ▸ measure.start,marked_read measure.observe,sameSize ▸ measure.drain⟩
  rw [sameSize] at clear still ⊢
  have code := marked_at (m:=0) (xs:=xs) (ys:=ys) (x:=x)
  rw [Nat.zero_add] at code
  have a := q.edge fixed code selected clear still
  simpa only [marked_count] using a

theorem Offers.test {P : Nat → Prop} {p' : Program} {rx : Execution a p'}
    (first : Offers ext xs.length P)
    (fixed : Installed b [0] ext t (panel xs))
    (measure : Reader b [0] h ext bothAt t (panel xs))
    (clear : Clear b [0] (Duplex.stop t xs.length) xs.length)
    (still : Still b [0] (Duplex.stop t xs.length) xs.length)
    (q : Policy h rx t xs.length (fun m => m=1)) :
    ∃ k, Line.Least P k ∧ ∃ x : Bool, xs[k]? = some x ∧
      Cadence.Sample rx (t+1) (stamp t xs.length x.toNat) (x = true) := by
  obtain ⟨k,cut,pick,selected⟩ := first
  refine ⟨k,pick,xs[k],List.getElem?_eq_getElem cut,?_⟩
  have eq := List.take_append_drop k xs
  rw [List.drop_eq_getElem_cons cut] at eq
  have len : (xs.take k).length = k := by simp [Nat.min_eq_left (Nat.le_of_lt cut)]
  obtain ⟨bound,edge⟩ := marked_edge (xs:=xs.take k) (ys:=xs.drop (k+1)) (x:=xs[k])
    (by rwa [eq]) (by rwa [eq]) (by simpa only [eq,panel,List.length_map] using clear)
    (by simpa only [eq,panel,List.length_map] using still) (by rwa [len])
  rw [eq,panel,List.length_map] at bound edge
  have y := q.read bound edge
  simpa using y

end Pinwheel.Collective.Flow.Return
