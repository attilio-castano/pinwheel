import Pinwheel.Collective.SubscriptionTrade

/-! A flexible site has some test accepting at least two letters in a
single configuration. The proof needs no assumptions about how any
volunteer sets this mask, or about what the other tests require. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool}

def accepts : Option (List Bool) → Nat → Prop
  | none,a => a = 0
  | some _,0 => False
  | some cs,j+1 => cs[j]? = some true

def palette : List (Row n) → Fin n → Name → Prop
  | [],_,[] => True
  | o::rs,i,a::x => accepts (o.test i) a ∧ palette rs i x
  | _,_,_ => False

def extra (mask : Option (List Bool)) :=
  ∃ a b, accepts mask a ∧ accepts mask b ∧ a ≠ b

def Flexible (rs : List (Row n)) (i : Fin n) := ∃ o ∈ rs, extra (o.test i)

theorem allows (h : witness mask bs a) : accepts mask a := by
  cases mask <;> cases a <;> simp_all [accepts,witness]

theorem gets {c : Option (List Bool)} (h : accepts mask a)
    (m : witness c bs b) (e : a = 0 ∨ a = b) : witness mask bs a := by
  rcases e with rfl|rfl
  · cases mask <;> simp_all [witness,accepts]
  cases mask <;> cases c <;> cases a <;> simp_all [witness,accepts]

theorem recorded (h : Cert rs i x) : palette rs i x := by
  induction rs generalizing x
  · cases x <;> simp_all [Cert,palette]
  rename_i o rs ih
  cases x
  · contradiction
  rw [Cert] at h
  exact ⟨allows h.1,ih h.2⟩

theorem palette.heard (p : palette rs i x) (q : Cert rs j y) (e : below x y) :
    Stars.heard rs i j := by
  induction rs generalizing x y
  · simp [Stars.heard]
  rename_i o rs ih
  cases x <;> cases y <;> simp only [palette,Cert] at p q <;> try contradiction
  rw [below] at e
  exact heard_cons.mpr ⟨has_witness.mpr ⟨_,gets p.1 q.1 e.1⟩,ih p.2 q.2 e.2⟩

theorem extra.new (e : extra mask) (a : Nat) :
    ∃ b, accepts mask b ∧ a ≠ b := by
  obtain ⟨u,v,t,q,p⟩ := e
  by_cases w : a = u
  · exact ⟨v,q,by omega⟩
  exact ⟨u,t,w⟩

theorem other (t : o.width = u) (h : accepts (o.test i) a) (e : extra (o.test i)) :
    ∃ b ∈ choices u a, accepts (o.test i) b := by
  obtain ⟨b,q,m⟩ := e.new a
  refine ⟨b,choice.mpr ?_,q⟩
  cases c : o.test i
  · simp [c,accepts] at q h
    omega
  rename_i ds
  have y := o.size i ds c
  cases a <;> cases b <;> simp [c,accepts] at h q ⊢
  have := (List.getElem?_eq_some_iff.mp q).choose
  omega

theorem variation (p : palette rs i x) (w : widths rs = grid u r)
    (e : Flexible rs i) : ∃ y ∈ peers u x, palette rs i y := by
  induction rs generalizing x r
  · simp [Flexible] at e
  rename_i o rs ih
  cases x
  · contradiction
  rename_i a x
  rw [palette] at p
  cases r
  · simp [widths,grid] at w
  rename_i r
  rw [grid_succ,widths,List.map_cons,List.cons.injEq] at w
  obtain ⟨q,m,f⟩ := e
  rcases List.mem_cons.mp m with rfl|b
  · obtain ⟨t,v,h⟩ := other w.1 p.1 f
    exact ⟨t::x,adjacent.mpr (.inl ⟨v,rfl⟩),h,p.2⟩
  obtain ⟨y,v,h⟩ := ih p.2 w.2 ⟨_,b,f⟩
  exact ⟨a::y,adjacent.mpr (.inr ⟨rfl,v⟩),p.1,h⟩

end Pinwheel.Collective.Subscription
