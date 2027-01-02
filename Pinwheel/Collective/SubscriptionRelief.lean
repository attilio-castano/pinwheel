import Pinwheel.Collective.SubscriptionNeighbors

/-! An additional effective bit must preserve every single call. Thus the
extra signature cannot lie below any member, including those at higher
ranks. Extra signatures may coincide. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool} {alt : Name → Name} {j : Int}

structure Safe (u : Nat) (l : Family) (f : Name → Bool) (alt : Name → Name) : Prop where
  near : ∀ x ∈ l, f x = true → alt x ∈ peers u x
  free : ∀ x ∈ l, f x = true → ∀ y ∈ l, ¬below (alt x) y

def expanded (l : Family) (f : Name → Bool) (alt : Name → Name) :=
  l ++ (l.filter f).map alt

noncomputable def reserve (l : Family) (f : Name → Bool) (alt : Name → Name) :=
  lit (expanded l f alt)

noncomputable def spare (l : Family) (f : Name → Bool) (alt : Name → Name) :=
  fun x => reserve l f alt x && !enrolled l x

theorem joined (m : x ∈ l) : reserve l f alt x = true := by
  exact light.mpr ⟨_,List.mem_append_left _ m,Stars.refl _⟩

theorem reserved (m : x ∈ l) (p : f x = true) : reserve l f alt (alt x) = true := by
  apply light.mpr
  exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,p⟩,rfl⟩),Stars.refl _⟩

theorem further (m : reserve l f alt x = true) (e : below x y) : reserve l f alt y = true := by
  obtain ⟨v,p,a⟩ := light.mp m
  exact light.mpr ⟨_,p,Stars.trans a e⟩

theorem included (m : lit l x = true) (e : below x y) : reserve l f alt y = true := by
  obtain ⟨v,p,a⟩ := light.mp m
  exact further (joined p) (Stars.trans a e)

theorem Safe.unused (h : Safe u l f alt) (m : x ∈ l) (p : f x = true) : alt x ∉ l := by
  exact fun q => h.free _ m p _ q (Stars.refl _)

theorem Safe.transfer (h : Safe u l f alt) (a : Antichain l) :
    Raise (reserve l f alt) (spare l f alt) := by
  intro x y m e k
  refine Bool.and_eq_true_iff.mpr ⟨further m e,?_⟩
  have z : y ∉ l := by
    intro b
    obtain ⟨v,q,s⟩ := light.mp m
    rcases List.mem_append.mp q with r|r
    · have u := a _ r _ b (Stars.trans s e)
      have := (weight s).1
      rw [u] at this
      omega
    obtain ⟨w,i,rfl⟩ := List.mem_map.mp r
    obtain ⟨p,j⟩ := List.mem_filter.mp i
    exact h.free _ p j _ b (Stars.trans s e)
  simp [enrolled,z]

theorem reserve_bill :
    mass w j (reserve l f alt) = mass w j (spare l f alt) + (counted l w j).length := by
  have h := (List.filter_append_perm (fun x => !enrolled l x)
    ((layer w j).filter (reserve l f alt))).length_eq
  simp only [List.length_append,List.filter_filter,Bool.not_not] at h
  have same : (fun a => reserve l f alt a && enrolled l a) = enrolled l := by
    funext a
    by_cases m : a ∈ l
    · simp [enrolled,m,joined m]
    simp [enrolled,m]
  simp only [Bool.and_comm _ (reserve l f alt _)] at h
  rw [same] at h
  exact h.symm

end Pinwheel.Collective.Subscription
