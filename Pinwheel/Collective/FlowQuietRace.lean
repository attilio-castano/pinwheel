import Pinwheel.Collective.FlowQuietSelect

/-! The earliest reply is a pair of addresses. Nobody reads
either one before the final decision. The unconditional fallback
is crew 3. Ineligible responders finish after the race. -/
namespace Pinwheel.Collective.Flow.Quiet

open Return Line

abbrev Delays := Nat → Crew

def column (book : List Nat) (i j : Nat) :=
  (book[j]?.getD 0).testBit i

def due (j i : Nat) := 302 + 36*j + 9*i

def arrived (l : Delays) (book : List Nat) (j v i : Nat) :=
  if i = 3 then v + 37 + (l 3).reply.val
  else pick (l i) (column book i) j v + 5 + 9*i + (l i).reply.val

def race (l : Delays) (book : List Nat) (j v t : Nat) :=
  ∃ i ≤ 3, During t (arrived l book j v i) 4

def eligible (book : List Nat) (j i : Nat) :=
  Six.names (book[j]?.getD 0) i

variable {j t v i k a b : Nat} {d : Lag} (l : Delays) (book : List Nat)

theorem chosen :
    Search.bookAt book j ≤ 3 ∧ Least (fun i => eligible book j i) (Search.bookAt book j) := by
  exact Search.finds (n:=3) (p:=eligible book j) (by simp [eligible,Six.names])

theorem delay (yes : eligible book j i) :
    v + 10 + 9*i ≤ arrived l book j v i ∧
    arrived l book j v i ≤ v + 14 + 9*i := by
  by_cases m : i = 3
  · subst i
    simp only [arrived,if_true]
    omega
  have h : column book i j = true := by simpa [eligible,Six.names,m,column] using yes
  simp only [arrived,m,if_false,pick,h,if_true,asked]
  omega

theorem cleanup (no : ¬eligible book j i) :
    554 ≤ arrived l book j v i ∧ arrived l book j v i ≤ 558+9*i := by
  have h : i ≠ 3 ∧ column book i j = false := by simpa [eligible,Six.names,column] using no
  simp only [arrived,h.1,if_false,pick,h.2,Bool.false_eq_true,force]
  omega

theorem bounds (row : v = slot (j+1) + d.val) (yes : eligible book j i) :
    due j i ≤ arrived l book j v i ∧ arrived l book j v i ≤ due j i + 6 := by
  have b := delay (v:=v) l book yes
  unfold slot at row
  unfold due
  omega

theorem deadline (row : v = slot (j+1) + d.val) (size : j ≤ 6)
    (small : k ≤ 3) (yes : eligible book j k) :
    arrived l book j v k ≤ 549 := by
  by_cases h : k = 3
  · subst k
    rw [arrived,if_pos rfl]
    unfold slot at row
    omega
  have lim := (bounds l book row yes).2
  unfold due at lim
  omega

theorem earliest (row : v = slot (j+1) + d.val) (size : j ≤ 6)
    (wins : Search.bookAt book j = k) (i : Nat) :
    arrived l book j v k ≤ arrived l book j v i := by
  have s := chosen (j:=j) book
  rw [wins] at s
  by_cases yes : eligible book j i
  · have order := s.2.first yes
    obtain h|h := Nat.eq_or_lt_of_le order
    · simp [h]
    have a := (delay (v:=v) l book s.2.1).2
    have b := (delay (v:=v) l book yes).1
    omega
  have a := deadline l book row size s.1 s.2.1
  have b := (cleanup (v:=v) l book yes).1
  omega

theorem winner (row : v = slot (j+1) + d.val) (size : j ≤ 6)
    (wins : Search.bookAt book j = k) :
    Hit (race l book j v) 302 250 (arrived l book j v k) := by
  have s := chosen (j:=j) book
  rw [wins] at s
  have lo := (bounds l book row s.2.1).1
  unfold due at lo
  have hi := deadline l book row size s.1 s.2.1
  refine ⟨by omega,by omega,⟨k,s.1,Nat.le_refl _,by omega⟩,?_⟩
  rintro t _ lt ⟨i,_,h,_⟩
  exact (Nat.not_lt_of_le (Nat.le_trans (earliest l book row size wins i) h)) lt

def decode (t : Nat) := ((t-302)/36, (t-302)/9%4)

def reply (p : Join) (a b : Nat) :=
  arrived l book (Edit.firstJob a b) (first p a b) (Edit.assigned a b book)

theorem invert (small : k ≤ 3) (lo : due j k ≤ t) (hi : t ≤ due j k + 6) :
    decode t = (j,k) := by
  unfold due at lo hi
  unfold decode
  rw [Prod.mk.injEq]
  constructor <;> omega

theorem read (p : Join) :
    let j := Edit.firstJob a b
    let k := Edit.assigned a b book
    let v := first p a b
    let r := reply l book p a b
    Hit (race l book j v) 302 250 r ∧ decode r = (j,k) ∧
    due j k ≤ r ∧ r ≤ due j k + 6 := by
  have row : first p a b = slot (Edit.firstJob a b+1) + p.clock.val := rfl
  obtain ⟨s,h,_⟩ := chosen (j:=Edit.firstJob a b) book
  obtain ⟨lo,hi⟩ := bounds l book row h
  exact ⟨winner l book row Edit.found.1 rfl,invert s lo hi,lo,hi⟩

end Pinwheel.Collective.Flow.Quiet
