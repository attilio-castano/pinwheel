import Pinwheel.Collective.FlowReturnBook

/-! A fixed directory maps one bounded address signal to another. -/
namespace Pinwheel.Collective.Flow.Return

open Duplex Line Program.StreamingReady Pipeline
variable {a f c t n k j δ : Nat} {lag delay : Nat → Nat}
  {p0 : Program} {h : Execution a p0} {b : Inhibit.Board a Nat}
  {g : List Nat} {table l r : List (Nat → Bool)} {x : Nat → Bool}
  {ext : Nat → Nat → Bool} {P : Nat → Prop}

/-- An address signal has a range and the predicate whose first witness it names. -/
def Offers (ext : Nat → Nat → Bool) (size : Nat) (P : Nat → Prop) :=
  ∃ k < size, Least P k ∧ Delivers ext k

/-- A table after P. The first true row of P supplies the requested set. -/
def ask (P : Nat → Prop) (g : List Nat) (table : List (Nat → Bool)) (j : Nat) :=
  ∃ k x, Least P k ∧ table[k]? = some x ∧ eligible g x j

def opening (t n : Nat) (g : List Nat) (table : List (Nat → Bool)) :=
  Signal.origin t (book n g table).length 0

theorem parts (cut : k < table.length) :
    ∃ l x r, table = l ++ x :: r ∧ k = l.length := by
  induction table generalizing k
  · simp at cut
  rename_i x table ih
  cases k
  · exact ⟨[],x,table,rfl,rfl⟩
  rename_i k
  obtain ⟨l,y,r,h,e⟩ := ih (k:=k) (by simpa using cut)
  exact ⟨x::l,y,r,by simp [h],by simp [e]⟩

theorem ask_row (pick : Least P l.length) :
    ask P g (l ++ x :: r) j ↔ eligible g x j := by
  constructor
  · rintro ⟨k,y,h,row,z⟩
    rw [h.unique pick,List.getElem?_append_right (Nat.le_refl _)] at row
    simp at row
    exact row ▸ z
  exact fun h => ⟨_,_,pick,by rw [List.getElem?_append_right (Nat.le_refl _)]; simp,h⟩

theorem Offers.thenAsk (first : Offers ext table.length P)
    (spare : n ∉ g) (all : ∀ x ∈ table, ∃ i ∈ g, x i = true)
    (fixed : Installed b g ext t (book n g table))
    (finish : Emits b g t (book n g table).length)
    (wire : ∀ i ∈ g, delay i ≤ 8) (inst : Adapter true h f)
    (clock : ∀ i, lag i ≤ c) (budget : c+δ ≤ 1)
    (start : f+2 = opening t n g table+12*table.length+8)
    (pins : Link h g (Signal.track b) delay lag (f+2) (12*g.length))
    (quiet : ∀ i ≥ f+2, (h.input i).command ≠ 3) :
    Offers (overlay h f δ) g.length (ask P g table) := by
  obtain ⟨k,cut,pick,sent⟩ := first
  obtain ⟨l,x,r,rfl,rfl⟩ := parts cut
  have dates := fixed.read spare finish sent
  have y : (l ++ x :: r).length = rows l r := by simp [rows]; omega
  rw [opening,y] at start
  obtain ⟨j,e,z,d⟩ := call spare wire (all x (by simp)) dates inst clock budget start pins quiet
  refine ⟨j,e,⟨(ask_row pick).mpr z.1,?_⟩,d⟩
  exact fun i lo p => z.2 i lo ((ask_row pick).mp p)

/-- Convert the conclusion of Return.bridge, retaining the all-served address. -/
theorem fromJobs (first : ∃ k ≤ n, Least P k ∧ Delivers ext k) :
    Offers ext (n+1) P := by
  obtain ⟨k,cut,z⟩ := first
  exact ⟨k,Nat.lt_succ_of_le cut,z⟩

end Pinwheel.Collective.Flow.Return
