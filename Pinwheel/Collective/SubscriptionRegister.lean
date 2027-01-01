import Pinwheel.Collective.SubscriptionDistance

/-! Reserve the holes. Every other name on the layer remains individually
addressable. Give it the nearest hole if it has one at distance one. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool} {home backup showAt : Fin n → Name} {onAir : Fin n → Bool} {holes : Family}

def unused (u r k : Nat) (holes : Family) :=
  (layer (grid u r) k).filter (fun x => !enrolled holes x)

def lookup (u : Nat) (holes : Family) (x : Name) :=
  (holes.find? (fun y => decide (x ∈ peers u y))).getD x

def others (u : Nat) (holes : Family) := holes.flatMap (peers u)

theorem available_name : x ∈ unused u r k holes ↔ x ∈ layer (grid u r) k ∧ x ∉ holes := by
  simp [unused,enrolled]

theorem available_unique : (unused u r k holes).Nodup := by
  exact List.Nodup.sublist List.filter_sublist distinct

theorem Pack.population (h : Pack u r k holes) :
    (unused u r k holes).length + holes.length = number (grid u r) k := by
  let w := grid u r
  have e := (List.filter_append_perm (enrolled holes) (layer w k)).length_eq
  have m (x : Name) : x ∈ counted holes w k ↔ x ∈ holes := by
    simp [counted,enrolled]
    exact fun y => h.1 y
  have a := List.Nodup.length_le_of_subset h.unique (fun x b => (m x).mpr b)
  have g : (counted holes w k).Nodup := List.Nodup.sublist List.filter_sublist distinct
  have b := g.length_le_of_subset (fun x q => (m x).mp q)
  rw [List.length_append,size] at e
  rw [Nat.add_comm,Nat.le_antisymm a b]
  exact e

theorem Pack.in_layer (h : Pack u r k holes) (e : y ∈ holes) :
    possible (grid u r) y ∧ rank y = k := by
  exact mem_layer.mp (h.1 e)

theorem Pack.away (h : Pack u r k holes) (a : y ∈ holes) (e : x ∈ peers u y) :
    x ∈ unused u r k holes := by
  obtain ⟨p,q⟩ := h.in_layer a
  have m := peer p e
  refine available_name.mpr ⟨mem_layer.mpr ⟨m.1,m.2.1.trans q⟩,?_⟩
  intro z
  obtain ⟨v,t⟩ := one_away e
  have w : y ≠ x := by rintro rfl; simp [same] at t
  exact (distant h.2 a z w).elim (fun g => g v) (fun g => by omega)

theorem Pack.single (h : Pack u r k holes) (m : y ∈ holes) (p : z ∈ holes)
    (e : x ∈ peers u y) (d : x ∈ peers u z) : y = z := by
  by_cases v : y = z
  · exact v
  exact (apart.disjoint (distant h.2 m p v) e d).elim

theorem Pack.at_one (h : Pack u r k holes) (p : y ∈ holes) (e : x ∈ peers u y) :
    lookup u holes x = y := by
  unfold lookup
  cases z : holes.find? (fun y => decide (x ∈ peers u y))
  · exact ((List.find?_eq_none.mp z) _ p (decide_eq_true e)).elim
  have a := List.find?_some z
  exact h.single (List.mem_of_find?_eq_some z) p (of_decide_eq_true a) e

theorem lookup_cases : lookup u holes x = x ∨
    (lookup u holes x ∈ holes ∧ x ∈ peers u (lookup u holes x)) := by
  unfold lookup
  cases e : holes.find? (fun y => decide (x ∈ peers u y))
  · exact .inl rfl
  have a := List.find?_some e
  exact .inr ⟨List.mem_of_find?_eq_some e,of_decide_eq_true a⟩

theorem Pack.lookup_matches (h : Pack u r k holes) (e : x ∈ unused u r k holes) :
    One u r x (lookup u holes x) := by
  refine ⟨(mem_layer.mp (available_name.mp e).1).1,?_⟩
  rcases lookup_cases (u:=u) (holes:=holes) (x:=x) with p|⟨p,d⟩
  · exact .inl p
  exact .inr (peer (h.in_layer p).1 d).2.2

end Pinwheel.Collective.Subscription
