import Pinwheel.Collective.SubscriptionLetters

/-! Count the same directed pair by the partial address obtained on deleting
the differing coordinate. A wildcard can be filled by any ordered pair
of distinct positive letters. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}

abbrev Arc := Name × Name

def prefixed (a : Nat) (p : Arc) : Arc := (a::p.1,a::p.2)

def face : Name → Name → Name
  | a::x,b::y => (if a = b then a else 0) :: face x y
  | _,_ => []

def pairRow (u : Nat) (x : Name) (a : Nat) :=
  (choices u a).map (fun b => (a::x,b::x))

def pairList (u : Nat) (x : Name) := (List.range' 1 u).flatMap (pairRow u x)

def forks (u : Nat) : Name → List Arc
  | [] => []
  | a::x => (if a = 0 then pairList u x else []) ++ (forks u x).map (prefixed a)

def spread (u r k : Nat) := (r-k)*(u*(u-1))

theorem on_face : face x x = x := by
  induction x <;> simp [face, *]

theorem pair_member : (y,z) ∈ pairList u x ↔
    ∃ a b, a ≤ u ∧ b ∈ choices u a ∧ y = a::x ∧ z = b::x := by
  simp only [pairList,pairRow,List.mem_flatMap,List.mem_map,Prod.mk.injEq,in_letters]
  constructor
  · rintro ⟨a,⟨_,h⟩,b,e,p,q⟩
    exact ⟨a,b,h,e,p.symm,q.symm⟩
  rintro ⟨a,b,h,e,p,q⟩
  exact ⟨a,⟨(choice.mp e).1,h⟩,b,e,p.symm,q.symm⟩

theorem unique_pairs : (pairList u x).Nodup := by
  apply flat_unique (List.nodup_range' 1)
  · intro a _
    apply map_unique unique_choices
    intro b _ c _ e
    exact (List.cons.inj (Prod.mk.inj e).2).1
  intro a _ b _ y h g
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,_,p⟩ := List.mem_map.mp g
  exact (List.cons.inj (Prod.mk.inj p).1).1.symm

theorem pair_count : (pairList u x).length = u*(u-1) := by
  rw [pairList,flat_size (k:=u-1),List.length_range',Nat.mul_comm]
  intro a p
  obtain ⟨h,m⟩ := in_letters.mp p
  rw [pairRow,List.length_map,choice_count h m]

theorem unique_forks : (forks u x).Nodup := by
  induction x
  · exact List.nodup_nil
  rename_i a x ih
  rw [forks,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · split
    · exact unique_pairs
    exact List.nodup_nil
  · apply map_unique ih
    rintro ⟨x,y⟩ _ ⟨z,t⟩ _ e
    simp [prefixed] at e
    exact Prod.ext e.1 e.2
  rintro ⟨x,y⟩ m p n e
  split at m
  · obtain ⟨i,j,_,c,rfl,rfl⟩ := pair_member.mp m
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp n
    simp [prefixed] at e
    have := choice.mp c
    grind
  contradiction

end Pinwheel.Collective.Subscription
