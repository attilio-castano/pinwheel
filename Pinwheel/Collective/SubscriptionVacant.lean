import Pinwheel.Collective.SubscriptionMasks

/-! If a mask accepts a second letter, replace the chosen witness in
that row only. The resulting address has to be vacant. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool} {code : Fin n → Name}

def Room (u : Nat) (l : Family) (x : Name) :=
  ∃ y ∈ peers u x, ∀ z ∈ l, ¬below y z

noncomputable def eligible (u : Nat) (l : Family) (x : Name) : Bool := by
  classical
  exact decide (Room u l x)

noncomputable def substitute (u : Nat) (l : Family) (x : Name) : Name := by
  classical
  exact if h : Room u l x then h.choose else []

noncomputable def flex (rs : List (Row n)) (i : Fin n) : Bool := by
  classical
  exact decide (Flexible rs i)

noncomputable def volunteers (rs : List (Row n)) :=
  ((List.finRange n).filter (flex rs)).length

theorem can : eligible u l x = true ↔ Room u l x := by
  simp [eligible]

theorem eligibility : Safe u l (eligible u l) (substitute u l) := by
  constructor
  · intro x _ e
    have y := can.mp e
    rw [substitute,dif_pos y]
    exact y.choose_spec.1
  intro x _ e
  have y := can.mp e
  rw [substitute,dif_pos y]
  exact y.choose_spec.2

theorem different (e : y ∈ peers u x) : ¬below y x := by
  induction x generalizing y
  · contradiction
  rename_i a x ih
  cases y
  · exact (no_empty_peer e).elim
  rename_i b y
  rw [adjacent] at e
  rw [below]
  rcases e with ⟨m,_⟩|⟨_,q⟩
  · have := choice.mp m
    grind
  exact fun h => ih q h.2

theorem available (h : Isolates rs) (w : widths rs = grid u r)
    (c : ∀ i, Cert rs i (code i)) (e : Flexible rs i) : Room u (names code) (code i) := by
  obtain ⟨y,q,m⟩ := variation (recorded (c i)) w e
  refine ⟨y,q,?_⟩
  intro z p a
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp p
  have b := (h i j).mp (m.heard (c j) a)
  rw [←b] at a
  exact different q a

theorem can_count (h : Isolates rs) (w : widths rs = grid u r)
    (c : ∀ i, Cert rs i (code i)) :
    volunteers rs ≤ ((names code).filter (eligible u (names code))).length := by
  rw [volunteers,names,List.filter_map,List.length_map]
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist (List.nodup_finRange _))
  intro i e
  obtain ⟨p,q⟩ := List.mem_filter.mp e
  exact List.mem_filter.mpr ⟨p,can.mpr (available h w c (i:=i) (by simpa [flex] using q))⟩

end Pinwheel.Collective.Subscription
