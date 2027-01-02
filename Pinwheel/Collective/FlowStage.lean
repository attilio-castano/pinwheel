import Pinwheel.Collective.FlowRoute

/-! Compose installed words with an exact duration and a representation
at each end. The function runs only in the specification. -/
namespace Pinwheel.Collective.Flow

open Duplex

variable {ι κ α β γ : Type} {g : List ι} {k : List κ}
  {I : α → Pool ι} {J : β → Pool ι} {K : γ → Pool ι}
  {f : α → β} {h : β → γ} {m n j : Nat}
  {x : α} {i : ι} {a : κ → Option ι}
  {v : α → Bool} {b : β → Bool} {q : Listen.Test}

structure Stage (g : List ι) (input : α → Pool ι) (output : β → Pool ι)
    (fn : α → β) (slots : Nat) where
  code : List (Action ι)
  time : code.length = slots
  moves : ∀ x, Moves g (input x) code (output (fn x))

def Stage.skip (g : List ι) (I : α → Pool ι) : Stage g I I id 0 :=
  ⟨[],rfl,fun _ => Moves.nil⟩

def Stage.thenDo (u : Stage g I J f m) (w : Stage g J K h n) :
    Stage g I K (h ∘ f) (m+n) :=
  ⟨u.code ++ w.code,by simp [u.time,w.time],fun x => (u.moves x).trans (w.moves (f x))⟩

def Stage.route (u : Stage g I J f m) (e : Route.covers k a g) :
    Stage k (Route.region a ∘ I) (Route.region a ∘ J) f m :=
  ⟨Route.script a u.code,Route.size.trans u.time,fun x => e.moves (u.moves x)⟩

def Stage.bill (u : Stage g I J f m) (x : α) :=
  report (play g (encode (I x)) u.code)

def Stage.Sees (u : Stage g I J f m) (j : Nat) (v : α → Bool) (q : Listen.Test) :=
  ∀ x, Listen.Gives g (I x) u.code (J (f x)) j (v x) q

variable {u : Stage g I J f m} {w : Stage g J K h n}

theorem Stage.exact (u : Stage g I J f m) (x : α) :
    Realizes g (I x) u.code (u.bill x) ∧ (u.bill x).finish = J (f x) := by
  obtain ⟨r,e,k⟩ := u.moves x
  rw [bill,e _ decode_encode]
  exact ⟨e,k⟩

theorem Stage.limit (u : Stage g I J f m) (x : α) (i : ι) :
    (u.bill x).offers i ≤ m ∧ (u.bill x).holds i ≤ m := by
  simpa only [u.time] using (u.exact x).1.limit (i:=i)

theorem Stage.bill_then :
    (u.thenDo w).bill x = append (u.bill x) (w.bill (f x)) := by
  have a := u.exact x
  have b := w.exact (f x)
  rw [←a.2] at b
  exact (a.1.thenDo b.1) _ decode_encode

theorem Stage.bill_route (e : Route.covers k a g) :
    (u.route e).bill x = Route.price a (u.bill x) := by
  exact (e.realizes (u.exact x).1) _ decode_encode

theorem Stage.Sees.left (d : u.Sees j v q) (w : Stage g J K h n) :
    (u.thenDo w).Sees j v q := by
  exact fun y => (d y).suffix (w.moves _)

theorem Stage.Sees.right (d : w.Sees j b q) (u : Stage g I J f m) :
    (u.thenDo w).Sees (m+j) (b ∘ f) q := by
  intro y
  have z := (d (f y)).prefix (u.moves y)
  rw [u.time] at z
  exact z

theorem Stage.Sees.route (d : u.Sees j v q) (e : Route.covers k a g) :
    (u.route e).Sees j v q := by
  exact fun y => e.gives (d y)

def Stage.view (g : List ι) (f : α → β) (agrees : ∀ x, I x = J (f x)) :
    Stage g I J f 0 :=
  ⟨[],rfl,fun x => by rw [agrees]; exact Moves.nil⟩

theorem Stage.forget {y : α} (u : Stage g I J f m) (e : I x = I y) :
    J (f x) = J (f y) := by
  rw [←(u.exact x).2,←(u.exact y).2,bill,e]
  rfl

theorem Stage.Sees.observation (d : u.Sees j v q) (x : α) :
    Listen.answerAt q (u.bill x).words j (v x) := by
  obtain ⟨_,e,_,k⟩ := d x
  rwa [bill,e _ decode_encode]

theorem Stage.Sees.forget {y : α} (d : u.Sees j v q) (e : I x = I y) :
    v x = v y := by
  obtain ⟨p,a,h⟩ := d.observation x
  obtain ⟨r,b,k⟩ := d.observation y
  rw [Stage.bill,e] at a
  rw [Stage.bill,a] at b
  grind

theorem Stage.zero : Nonempty (Stage g I J f 0) ↔ ∀ x, I x = J (f x) := by
  constructor
  · rintro ⟨u⟩ x
    have k := (u.exact x).2
    rw [bill,List.eq_nil_of_length_eq_zero u.time] at k
    exact (decode_encode (s:=I x)).symm.trans k
  intro e
  exact ⟨view g f e⟩

end Pinwheel.Collective.Flow
