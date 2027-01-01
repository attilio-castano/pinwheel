import Pinwheel.Collective.SubscriptionConsent

/-! Names with distinct sets of waits cannot have a common recipient.
Within a fixed set of waits, require distance at least three. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool} {home backup showAt : Fin n → Name} {onAir : Fin n → Bool} {holes : Family}

def waits (x : Name) := x.map (fun a => decide (a = 0))

def unequal : Name → Name → Nat
  | a::x,b::y => unequal x y + (if a = b then 0 else 1)
  | _,_ => 0

def apart (x y : Name) := waits x ≠ waits y ∨ 3 ≤ unequal x y

def Pack (u r k : Nat) (holes : Family) :=
  holes ⊆ layer (grid u r) k ∧ holes.Pairwise apart

theorem same : unequal x x = 0 := by
  induction x <;> simp [unequal, *]

theorem symmetric : unequal x y = unequal y x := by
  induction x generalizing y
  · cases y <;> rfl
  rename_i a x ih
  cases y
  · rfl
  rename_i b y
  rw [unequal,unequal,ih]
  grind

theorem triangle (p : waits x = waits y) (q : waits y = waits z) :
    unequal x z ≤ unequal x y + unequal y z := by
  induction x generalizing y z
  · cases z <;> simp [unequal]
  rename_i a x ih
  cases y
  · simp [waits] at p
  cases z
  · simp [waits] at q
  rename_i b y c z
  have h := ih (List.cons.inj p).2 (List.cons.inj q).2
  simp only [unequal]
  grind

theorem one_away (p : y ∈ peers u x) : waits x = waits y ∧ unequal x y = 1 := by
  induction x generalizing y
  · contradiction
  rename_i a x ih
  cases y
  · exact (no_empty_peer p).elim
  rename_i b y
  rcases adjacent.mp p with ⟨e,rfl⟩|⟨rfl,m⟩
  · obtain ⟨s,t,_,q⟩ := choice.mp e
    simp [waits,unequal,same,q,Nat.ne_of_gt s,Nat.ne_of_gt t]
  obtain ⟨h,q⟩ := ih m
  simp only [waits,List.map_cons,unequal,q]
  unfold waits at h
  simp [h]

theorem apart.ne (h : apart x y) : x ≠ y := by
  rintro rfl
  simp [apart,same] at h

theorem apart.symm (h : apart x y) : apart y x := by
  unfold apart at *
  rw [symmetric]
  exact h.imp_left Ne.symm

theorem apart.disjoint (p : apart x y) (e : z ∈ peers u x) (b : z ∈ peers u y) : False := by
  obtain ⟨q,r⟩ := one_away e
  obtain ⟨s,t⟩ := one_away b
  have v := triangle q s.symm
  rw [symmetric (x:=z),r,t] at v
  exact p.elim (fun h => h (q.trans s.symm)) (fun h => by omega)

theorem Pack.unique (h : Pack u r k holes) : holes.Nodup := by
  exact List.Pairwise.imp (fun {_ _} a => a.ne) h.2

theorem distant (h : holes.Pairwise apart) (e : x ∈ holes) (f : y ∈ holes)
    (p : x ≠ y) : apart x y := by
  induction holes
  · contradiction
  rename_i a xs ih
  obtain ⟨m,q⟩ := List.pairwise_cons.mp h
  rcases List.mem_cons.mp e with rfl|s <;> rcases List.mem_cons.mp f with t|v
  · exact (p t.symm).elim
  · exact m _ v
  · subst a
    exact (m _ s).symm
  exact ih q s v

end Pinwheel.Collective.Subscription
