import Pinwheel.Collective.FlowCoverCount

/-! Collide a correct final pair and an incorrect one at the same meter total. -/
namespace Pinwheel.Collective.Flow.Cover

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {s t : Phase}
variable {w u v : List (Frame ι)} {x y : Frame ι}
  {l : List (Job ι)} {z : Job ι}
variable {j : Job ι} {a b d e : Pair}

/-- When the last mask is B alone, move its vote if both masks are B.
Otherwise keep the last B and add an early vote. -/
def damage (r m : Pair) : Pair × Pair :=
  if m = yesB then if r = yesB then (full,empty) else (yesB,full)
  else (blind r,empty)

def proper (j z : Job ι) : List (Frame ι) := [pick j,(z,yesB)]
def wrong (j z : Job ι) : List (Frame ι) :=
  [(j,(damage j.mask z.mask).1),(z,(damage j.mask z.mask).2)]

def receipt (s : Phase) (a b d e : Pair) :=
  let t := update s a full d
  let u := update t b full e
  (reduce u, (off t).toNat + (off u).toNat)

theorem count : score (proper j z) = score (wrong j z) := by
  simp [score,proper,wrong,pick]
  generalize j.mask = a
  generalize z.mask = b
  rcases a with ⟨u,v⟩; rcases b with ⟨r,s⟩
  cases u <;> cases v <;> cases r <;> cases s <;> decide +kernel

theorem good : Valid (proper j z) := by
  exact valid_cons.mpr ⟨exclusive_pick _,by simp [Valid,exclusive,yesB]⟩

theorem bad : ¬Valid (wrong j z) := by
  intro h
  have v := (valid_cons.mp (valid_cons.mp h).2).1
  simp [exclusive,damage] at v
  grind [empty,full]

set_option maxHeartbeats 1500000 in
theorem occupied (h : off (update s (blind a) full d) = true) :
    receipt s (blind a) yesB d e = receipt s (damage a b).1 (damage a b).2 d e := by
  cases s <;> grind [receipt,damage,blind,update,full,empty,yesA,yesB,reduce,off]

theorem collide (a : off (advance i s (pick j)) = true) :
    Same i s s (proper j z) (wrong j z) := by
  have v := occupied (a:=j.mask) (b:=z.mask) (s:=s) (d:=j.listen i) (e:=z.listen i) a
  simp only [receipt,Prod.mk.injEq] at v
  simp only [Same,proper,wrong,finish,cost,taps,List.map_cons,List.map_nil,follow,Tap.bill,Nat.add_zero]
  exact v

theorem unspent (a : Solves g ((l++[j])++[z])) :
    ¬∀ i ∈ g, spent (base (l++[j])) i = true := by
  intro h
  apply bad (j:=j) (z:=z)
  have c (i) (m : i ∈ g) : Same i .live .live (base l ++ proper j z) (base l ++ wrong j z) := by
    have r := h i m
    rw [base,List.map_append,spent,sequence] at r
    exact Same.prepend (collide r)
  have e : Valid (base l ++ wrong j z) :=
    a (by simp [source,proper,pick]) (by simp [source,wrong])
      (by rw [score_append,score_append,count]) c (valid_append.mpr ⟨clean,good⟩)
  exact (valid_append.mp e).2

theorem pair_bound (a : Solves g ((l++[j])++[z])) : ((l++[j])++[z]).length ≤ g.length := by
  have s := spent_bound a
  have t : (paid g (l++[j])).length < g.length := by
    apply Nat.lt_of_not_ge
    intro e
    exact unspent a (List.filter_eq_self.mp (List.filter_sublist.eq_of_length_le e))
  rw [List.length_append,List.length_singleton]
  omega

theorem singleton (a : Solves g [z]) : 1 ≤ g.length := by
  cases g
  · have u : Valid [pick z] := valid_cons.mpr ⟨exclusive_pick _,by simp [Valid]⟩
    have v : Valid [(z,empty)] := a rfl rfl (by simp [score,pick,no_count]) (by simp) u
    exact False.elim ((valid_cons.mp v).1 rfl)
  simp

theorem bound (a : Solves g l) : l.length ≤ g.length := by
  suffices e : ∀ r : List (Job ι), Solves g r.reverse → r.reverse.length ≤ g.length by
    simpa using e l.reverse (by simpa using a)
  rintro (_|⟨z,(_|⟨j,r⟩)⟩) h
  · simp
  · exact singleton h
  simp only [List.reverse_cons] at h ⊢
  exact pair_bound h

end Pinwheel.Collective.Flow.Cover
