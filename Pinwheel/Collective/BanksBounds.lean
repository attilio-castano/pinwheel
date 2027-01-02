import Pinwheel.Collective.BanksTape

/-! A single common START budget suffices even in a network with cycles. -/
namespace Pinwheel.Collective.Banks

open Inhibit Cycle Sink

variable {κ ι : Type} {a t n j : Nat} {g : Group ι} {wire : κ → κ}
  {b : κ → Board a ι} {s : κ → States ι} {u : κ → Command ι} {k : κ} {i : ι}
  {r d : κ → Counter ι} {w v : List (κ → Command ι)}

def blank : Wave κ ι := fun _ => reset
def allLive : Config κ ι := fun _ => initial

def left (n : Nat) (used : Bill κ ι) : Bill κ ι := fun k => reserve n (used k)
def enough (n : Nat) : Bill κ ι := fun _ => fixed n

theorem clear (wire : κ → κ) (g : Group ι) (s : Config κ ι) :
    advance wire g blank s = allLive := by
  funext k i
  simp [advance,blank,(quiet g _ reset rfl).2.2,update,allLive,initial]

theorem bill (wire : κ → κ) (g : Group ι) (s : Config κ ι) (w : List (Wave κ ι)) (k : κ) (i : ι) :
    let x := compute wire g s w
    x.rays k i ≤ w.length ∧ x.holds k i ≤ w.length := by
  induction w generalizing s
  · simp [compute,zero]
  rename_i u w ih
  have h := ih (advance wire g u s)
  dsimp only at h
  have p := Bool.toNat_le (listens (u k) (s k) i)
  have q := Bool.toNat_le (muted (advance wire g u s k i))
  simp only [compute,creditR,debit,List.length_cons]
  omega

theorem post (wire : κ → κ) (g : Group ι) (s : Config κ ι) (w : List (Wave κ ι)) :
    let x := compute wire g s w
    compute wire g s (w++[blank]) =
      ⟨allLive,fun k => x.bits k ++ [false],x.rays,x.holds⟩ := by
  rw [paste]
  simp [join,compute,clear,blank,yes,funext_iff,add,creditR,
    debit,zero,listens,muted,initial,allLive,reset]

theorem budget (le : ∀ k i, r k i ≤ n) : add r (left n r) = enough n := by
  funext k i
  have := le k i
  unfold add left enough reserve fixed
  omega

theorem program
    (sr : ∀ k, ∀ i ∈ g, Prepared ((b k).r i) relay t w.length)
    (sd : ∀ k, ∀ i ∈ g, Prepared ((b k).d i) detector t w.length)
    (linked : net b wire g t (w++[blank]))
    (quietEnd : ∀ k, Clear (b k) g (t+12*(w.length+1)) w.length) :
    let x := compute wire g allLive w
    signals b wire g allLive t (w++[blank]) ∧ ∀ k,
      observed (b k) g t (w.length+1) = x.bits k ++ [false] ∧
      Dates (b k) g (t+12*(w.length+1)) w.length (x.rays k) (x.holds k) := by
  let x := compute wire g allLive w
  have warm : Aligned b g t allLive (enough w.length) (enough w.length) :=
    fun k => ⟨fun i h => (sr k i h).waiting,fun i h => (sd k i h).waiting⟩
  have R := budget (fun k i => (bill wire g allLive w k i).1)
  have D := budget (fun k i => (bill wire g allLive w k i).2)
  obtain ⟨fin,proof⟩ := run (s:=allLive) (r:=left w.length x.rays)
    (d:=left w.length x.holds) linked (by unfold x; rw [post]; exact R.symm ▸ D.symm ▸ warm)
    (fun _ _ _ => Nat.succ_pos _) (fun _ _ _ => Nat.succ_pos _)
  simp only [post,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at fin
  refine ⟨proof,?_⟩
  intro k
  refine ⟨?_,(quietEnd k).readR (fin k),(quietEnd k).readD (fin k)⟩
  simpa [post] using read proof k

end Pinwheel.Collective.Banks
