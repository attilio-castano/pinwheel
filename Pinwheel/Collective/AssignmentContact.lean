import Pinwheel.Collective.AssignmentTier

/-! Turn some covers into listeners. Their zero bids can never assert B. -/
namespace Pinwheel.Collective.Assignment

open Standings (Field Member Column Live digit retire load enter)
open Duplex (Action Pair States Phase Offer vote next offers off play initial full)
open Inhibit (Group)

variable {ι : Type} {g : Group ι} {c o a h : Field ι} {i j : ι} {s t : States ι}
  {p : Column ι} {d k n m x y : Nat}

structure Roles (g : Group ι) (c o : Field ι) : Prop where
  apart : ∀ i ∈ g, o i = true → c i = false
  cover : ∃ j ∈ g, c j = false ∧ o j = false

structure Linked (g : Group ι) (c o : Field ι) (s t : States ι) : Prop where
  original : ∀ i ∈ g, o i = false → t i = s i
  cover : ∀ i ∈ g, c i = false → Live s i

structure Pulse (ι : Type) where
  key : Column ι
  marked : Field ι
  test : Field ι

inductive Event (ι : Type) where
  | compare (p : Pulse ι)
  | leave

def plain (c : Field ι) : Event ι → Action ι
  | .compare p => digit c p.key
  | .leave => retire c

def tap (c o : Field ι) (p : Pulse ι) : Action ι :=
  let u := digit c p.key
  ⟨fun i => if o i then (if p.marked i then .left else .silent) else u.offer i,
    fun i => if o i then ⟨false,p.test i⟩ else u.drop i, full⟩

def listen (c o : Field ι) : Event ι → Action ι
  | .compare p => tap c o p
  | .leave => retire c

variable {q : Pulse ι} {e : Event ι} {es fs : List (Event ι)}

theorem availableCover (no : c i = false) : Live (enter g c a) i := by
  simp [Live,enter,next,Duplex.update,initial,load,no]

theorem linked : Linked g c o (enter g c a) (enter g c a) := by
  exact ⟨fun _ _ _ => rfl,fun _ _ b => availableCover b⟩

theorem Roles.native (z : Roles g c o) (h : Member g c i) : o i = false := by
  apply Bool.eq_false_iff.mpr
  intro y
  exact Bool.noConfusion ((z.apart i h.1 y).symm.trans h.2)

theorem localOffer (l : Linked g c o s t) (hi : i ∈ g) (n : o i = false) :
    offers (listen c o e) t i = offers (plain c e) s i := by
  cases e <;> simp [offers,plain,listen,tap,n,l.original i hi n]

theorem right (z : Roles g c o) (l : Linked g c o s t) :
    (vote g (listen c o e) t).right = (vote g (plain c e) s).right := by
  apply Bool.eq_iff_iff.mpr
  have a (i : ι) (hi : i ∈ g) : offers (listen c o e) t i = .right ↔
      offers (plain c e) s i = .right := by
    cases h : o i
    · rw [localOffer l hi h]
    · have b := z.apart i hi h
      cases e <;> simp [plain,listen,tap,digit,retire,offers,Duplex.state,b,h] <;> grind
  simp [vote]
  grind

theorem left (z : Roles g c o) (l : Linked g c o s t) :
    (vote g (listen c o e) t).left = (vote g (plain c e) s).left := by
  cases e
  · rename_i p
    obtain ⟨j,h,n,b⟩ := z.cover
    have a : offers (plain c (.compare p)) s j = .left := by
      simp [plain,digit,offers,Duplex.state,n,off,show s j = .live from l.cover j h n]
    have v : offers (listen c o (.compare p)) t j = .left := (localOffer l h b).trans a
    apply Bool.eq_iff_iff.mpr
    simp only [vote,List.any_eq_true,beq_iff_eq]
    exact iff_of_true ⟨j,h,v⟩ ⟨j,h,a⟩
  · have a (i : ι) (hi : i ∈ g) : offers (retire c) t i = offers (retire c) s i := by
      cases h : o i
      · exact localOffer (e:=.leave) l hi h
      · simp [offers,retire,z.apart i hi h,Duplex.state]
    apply Bool.eq_iff_iff.mpr
    simp [vote,plain,listen]
    grind

theorem echo (z : Roles g c o) (l : Linked g c o s t) :
    vote g (listen c o e) t = vote g (plain c e) s := by
  have h := congr (congrArg Pair.mk (left (e:=e) z l)) (right (e:=e) z l)
  exact h

theorem advance (z : Roles g c o) (l : Linked g c o s t) :
    Linked g c o (next g (plain c e) s) (next g (listen c o e) t) := by
  constructor
  · intro i hi n
    unfold next
    rw [echo z l,l.original i hi n]
    cases e <;> simp [listen,plain,tap,digit,n]
  · intro i hi n
    simp only [Live,next,show s i = .live from l.cover i hi n,Duplex.update]
    cases e <;> simp [plain,digit,retire,n]

end Pinwheel.Collective.Assignment
