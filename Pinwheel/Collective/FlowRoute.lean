import Pinwheel.Collective.FlowTap
import Pinwheel.Collective.FlowPopulation
import Pinwheel.Collective.FlowListen

/-! Run a stage on a smaller register. Leave ready outsiders available.
The offers, holds and public observations on assigned roles are preserved. -/
namespace Pinwheel.Collective.Flow.Route

open Duplex

variable {ι α : Type} {g : List ι} {h : List α} {f : α → Option ι} {w : List (Action ι)}
  {x y : Pool ι} {z : Report ι} {j k : Nat} {v : Bool} {q : Listen.Test}

def address (f : α → Option ι) (a : α) : ι ⊕ Unit :=
  match f a with
  | some i => .inl i
  | none => .inr ()

def covers (h : List α) (f : α → Option ι) (g : List ι) :=
  ∀ i, i ∈ g ↔ ∃ a ∈ h, f a = some i

def extra (h : List α) (f : α → Option ι) :=
  if h.any (fun a => (f a).isNone) then [()] else []

def region (f : α → Option ι) (x : Pool ι) : Pool α :=
  Sum.elim x (fun _ => .ready) ∘ address f

def routed (f : α → Option ι) (u : Action ι) :=
  Copy.action (address f) (Tap.attach u (fun _ => empty))

def script (f : α → Option ι) (w : List (Action ι)) := w.map (routed f)

def price (f : α → Option ι) (z : Report ι) : Report α :=
  ⟨region f z.finish,z.words,
    Sum.elim z.offers (fun _ => 0) ∘ address f,Sum.elim z.holds (fun _ => 0) ∘ address f⟩

theorem active {a : α} {i : ι} : address f a = .inl i ↔ f a = some i := by
  cases z : f a <;> simp [address,z]

theorem reserve {a : α} : address f a = .inr () ↔ f a = none := by
  cases z : f a <;> simp [address,z]

theorem covers.image (p : covers h f g) :
    Copy.image h (address f) (Tap.group g (extra h f)) := by
  intro i
  cases i
  · simp [Tap.group,p _,active]
  rename_i u
  cases u
  simp [Tap.group,extra,reserve]

def deaf (_ : Nat) (_ : Unit) := empty

theorem blank {xs : List Pair} :
    follow .live (Tap.contacts deaf () k w xs) = .live ∧
    Tap.bill .live (Tap.contacts deaf () k w xs) = 0 := by
  induction w generalizing k xs
  · simp [Tap.contacts,follow,Tap.bill]
  rename_i a w ih
  cases xs
  · simp [Tap.contacts,follow,Tap.bill]
  rename_i b xs
  have e : update .live b a.keep (deaf k ()) = .live := by simp [deaf,empty,update]
  simp only [Tap.contacts,follow,Tap.bill,e]
  rw [show (off Phase.live).toNat = 0 from rfl,Nat.zero_add]
  exact ih

theorem via :
    (Tap.code deaf k w).map (Copy.action (address f)) = script f w := by
  induction w generalizing k
  · rfl
  rename_i a w ih
  rw [Tap.code,List.map_cons,ih]
  rfl

theorem account :
    Copy.expand (address f) (Tap.result deaf k w z) = price f z := by
  refine Copy.equality rfl ?_
  intro a
  simp only [Copy.expand,Tap.result,price,region,Function.comp_apply]
  cases address f a
  · simp
  rename_i u
  cases u
  simp [blank.1,blank.2,hold]

theorem covers.realizes (p : covers h f g) (u : Realizes g x w z) :
    Realizes h (region f x) (script f w) (price f z) := by
  have a := Copy.copy p.image (Tap.realizes (k:=0) (d:=deaf) u)
  rw [via,account] at a
  exact a

theorem covers.moves (p : covers h f g) (u : Moves g x w y) :
    Moves h (region f x) (script f w) (region f y) := by
  obtain ⟨r,e,rfl⟩ := u
  exact ⟨_,p.realizes e,rfl⟩

theorem covers.gives (p : covers h f g) (u : Listen.Gives g x w y j v q) :
    Listen.Gives h (region f x) (script f w) (region f y) j v q := by
  obtain ⟨r,e,rfl,m⟩ := u
  exact ⟨_,p.realizes e,rfl,m⟩

theorem size : (script f w).length = w.length := by
  exact List.length_map _

variable {β : Type} {b : List β} {p : β → Option α}

def link (p : β → Option α) (f : α → Option ι) (a : β) := (p a).bind f

theorem covers.linked (r : covers b p h) (s : covers h f g) :
    covers b (link p f) g := by
  intro i
  simp only [s i,r _,link,Option.bind_eq_some_iff]
  grind

def fill {δ : Type} (f : α → Option ι) (default : δ) (x : ι → δ) :=
  Sum.elim x (fun _ => default) ∘ address f

theorem at_role {a : α} {δ : Type} {d : δ} {u : ι → δ} :
    fill f d u a = (f a).elim d u := by
  cases z : f a <;> simp [fill,address,z]

theorem both {δ : Type} {d : δ} {u : ι → δ} :
    fill p d (fill f d u) = fill (link p f) d u := by
  funext a
  simp only [at_role,link]
  cases p a <;> simp [at_role]

theorem action {u : Action ι} : routed p (routed f u) = routed (link p f) u := by
  change Action.mk (fill p .silent (fill f .silent u.offer))
    (fill p empty (fill f empty u.drop)) u.keep = _
  rw [both,both]
  rfl

theorem nested : script p (script f w) = script (link p f) w := by
  simp [script,List.map_map,Function.comp_def,action]

theorem regions : region p (region f x) = region (link p f) x := by
  exact both

theorem prices : price p (price f z) = price (link p f) z := by
  change Report.mk (region p (region f z.finish)) z.words
    (fill p 0 (fill f 0 z.offers)) (fill p 0 (fill f 0 z.holds)) = _
  rw [regions,both,both]
  rfl

theorem serial {u : List (Action ι)} :
    script f (w ++ u) = script f w ++ script f u := by
  exact List.map_append

theorem identity : script some w = w := by
  have e : routed (ι:=ι) some = id := by funext a; rfl
  simp [script,e]

end Pinwheel.Collective.Flow.Route
