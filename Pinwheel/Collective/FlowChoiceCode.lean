import Pinwheel.Collective.FlowChoiceVote

/-! A fixed schedule without a read or branch at a node. One vote chooses
which of two pieces of code will have any effect. -/
namespace Pinwheel.Collective.Flow.Choice

open Screen
variable {α β γ : Type} {a : Bool} {x x' : Mask α} {y y' : Mask β}
  {P : Rule α} {Q : Rule β} {m n : Nat} {extra : Bool}
  {u : Vote α} {v : Vote β} {w : List (Vote α)} {l : List (Vote β)}

def together (w : List (Vote α)) (l : List (Vote β)) :=
  overlay w [] ++ overlay [] l

def pick : Vote (α ⊕ β) :=
  merge ⟨everybody,nobody⟩ ⟨nobody,everybody⟩

def alternative (w : List (Vote α)) (l : List (Vote β)) :=
  pick :: overlay w l

theorem times :
    (together w l).length = w.length + l.length ∧
    (alternative w l).length = max w.length l.length + 1 := by
  simp [together,alternative,duration]

theorem Implements.both_ok (h : Implements P w) (k : Implements Q l) :
    Implements (both P Q) (together w l) := by
  intro z
  rw [←split z,both,together,seq,parallel (by simp),parallel (by simp)]
  rw [h,k]
  rfl

theorem listener :
    cut (prefer P Q) (Sum.elim x y) pick =
      Sum.elim x (if P.jobs.any x then nobody else y) := by
  have z : Q.jobs.any (fun _ => false) = false := by simp
  rw [prefer,cut,pick,shared,gate]
  simp only [answer,everybody,nobody,Bool.and_true,Bool.and_false,z,Bool.or_false]
  congr 1 <;> funext i <;> cases P.jobs.any x <;> simp [keep,nobody,everybody]

theorem inactive (h : P.jobs.any x = false) : x = nobody := by
  funext i
  have e := List.any_eq_false.mp h _ (P.full i)
  simpa [nobody] using e

theorem Implements.prefer_ok (h : Implements P w) (k : Implements Q l) :
    Implements (prefer P Q) (alternative w l) := by
  intro z
  rw [←split z,alternative,cons,listener]
  generalize z ∘ Sum.inl = x
  generalize z ∘ Sum.inr = y
  have r : x = nobody ∨ w = [] ∨ (if P.jobs.any x then nobody else y) = nobody ∨ l = [] := by
    cases c : P.jobs.any x
    · exact .inl (inactive c)
    simp
  rw [prefer,parallel r,h,k]
  funext j
  cases j
  · rfl
  rw [right]
  cases c : P.jobs.any x <;> simp [Q.empty,nobody]

structure Plan (P : Rule α) (m n t : Nat) where
  polls : List (Mask α)
  votes : List (Vote α)
  cost : polls.length = m
  exactCost : Exact P polls
  cases : Witness P n
  time : votes.length = t
  live : Implements P votes

variable {m' n' t t' : Nat}

def leaf (g : List α) (h : Covers g) (u : g ≠ []) : Plan (block g h u) 0 1 0 :=
  ⟨[],[],rfl,start g h u,one _,rfl,fun _ => rfl⟩

def Plan.both (r : Plan P m n t) (s : Plan Q m' n' t') :
    Plan (Choice.both P Q) (m+m') (n*n') (t+t') := by
  refine ⟨_,_,?_,r.exactCost.pair s.exactCost false,r.cases.product s.cases,?_,r.live.both_ok s.live⟩
  · rw [total,r.cost,s.cost]; rfl
  rw [times.1,r.time,s.time]

def Plan.prefer (r : Plan P m n t) (s : Plan Q m' n' t') :
    Plan (Choice.prefer P Q) (m+m'+1) (n+n') (max t t'+1) := by
  refine ⟨_,_,?_,r.exactCost.pair s.exactCost true,r.cases.sum s.cases,?_,r.live.prefer_ok s.live⟩
  · rw [total,r.cost,s.cost]; rfl
  rw [times.2,r.time,s.time]

theorem Plan.batch_bound (r : Plan P m n t) {f : Offers α γ} {l : List γ}
    (h : Tells P extra f l) : m + extra.toNat ≤ l.length := by
  rw [←r.cost]
  exact r.exactCost.price.bound h

theorem Plan.public_bound (r : Plan P m n t) (e : n = 2^t)
    {f : Mask α → Admit.Message t'} (h : Informs P extra f) : t ≤ t' := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [←e]
  exact r.cases.binary h

theorem Plan.scheduled (r : Plan P m n t) :
    (batch false false r.votes).length = t ∧
      Moves P.jobs (enroll x) (batch false false r.votes) (enroll (P.select x)) := by
  exact ⟨by simp [batch,r.time],r.live.realize⟩

end Pinwheel.Collective.Flow.Choice
