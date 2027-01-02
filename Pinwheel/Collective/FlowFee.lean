import Pinwheel.Collective.FlowMove
import Pinwheel.Collective.OpportunityProgram

/-! A voluntary silence is a local increment. Charge it even through
a timed macro. Recover the sum, plus one if still free, from the
two final balances using the existing dispatcher. -/
namespace Pinwheel.Collective.Flow.Fee

open Duplex

variable {ι : Type} {g : List ι} {i : ι} {s y : Pool ι} {v w : List (Action ι)}
  {u : Action ι} {r : Report ι} {p : States ι}

def count (g : List ι) (s : Pool ι) (w : List (Action ι)) :=
  Standings.cost g (encode s) w

def invoice (g : List ι) (s : Pool ι) (w : List (Action ι)) (y : Pool ι) (i : ι) :=
  count g s w i + (free (y i)).toNat

theorem balance (h : Realizes g s w r) (e : forget p = s) :
    r.offers i + r.holds i + Standings.cost g p w i + (!free (s i)).toNat =
      w.length + (!free (r.finish i)).toNat := by
  rw [←h p e,←e]
  simp only [report,project_hold]
  exact Standings.telescope _ _ _ _

theorem invariant (h : Realizes g s w r) (e : forget p = s) :
    Standings.cost g p w i = count g s w i := by
  have a := balance (i:=i) h e
  have b := balance (i:=i) h decode_encode
  rw [count]
  omega

theorem add {x : Pool ι} (a : Moves g s v y) (b : Moves g y w x) :
    count g s (v++w) i = count g s v i + count g y w i := by
  obtain ⟨q,h,rfl⟩ := a
  obtain ⟨_,k,_⟩ := b
  have p := congrArg Report.finish (h _ decode_encode)
  rw [count,Standings.append,invariant k p]
  rfl

theorem join (a : Valid v) (b : Valid w) :
    count g s (v++w) i = count g s v i + count g (finish g s v) w i := by
  exact add (ordered_move a rfl) (ordered_move b rfl)

theorem one : count g s [u] i = (free (s i) && u.offer i == .silent).toNat := by
  have a := project_hold (p:=encode s) (i:=i)
  rw [decode_encode] at a
  simp [count,Standings.cost,Standings.quietAt,←a]

theorem none (q : ∀ u ∈ w, u.offer i ≠ .silent) : count g s w i = 0 := by
  suffices k : ∀ p, Standings.cost g p w i = 0 from k _
  induction w
  · exact fun _ => rfl
  rename_i u w ih
  intro t
  simp [Standings.cost,Standings.quietAt,q _ List.mem_cons_self,
    ih fun _ m => q _ (List.mem_cons_of_mem _ m)]

theorem decoded (h : Realizes g (forget initial) w r) :
    Opportunity.read w.length (w.length-r.offers i) (w.length-r.holds i) =
      invoice g (forget initial) w r.finish i := by
  have m := balance (i:=i) h decode_encode
  have e : free (forget (initial (ι:=ι)) i) = true := rfl
  rw [e] at m
  obtain ⟨a,b⟩ := h.limit (i:=i)
  unfold Opportunity.read invoice count
  cases j : free (r.finish i) <;> simp [j] at m ⊢ <;> omega

open Program.StreamingReady Pipeline

variable {a b t : Nat} {board : Inhibit.Board a ι}
  {x y' : Program} {h : Execution a x} {rx : Execution b y'}
  {mask : Nat → Pair} {policy : Skew.Line}

theorem device (ok : Realizes g (forget initial) w r)
    (z : Given board g t w)
    (clear : Clear board g (stop t w.length) w.length)
    (still : Still board g (stop t w.length) w.length)
    (conf : CounterAt board g h mask t w) (q : Policy h rx t w.length policy) :
    let k := total mask t r.words
    observed board g t (w.length+1) = r.words++[empty] ∧
    Cadence.Sample rx (t+1) (stamp t w.length k) (policy k) ∧
    ∀ j ∈ g, Opportunity.ResultAt board t w.length j
      (invoice g (forget initial) w r.finish j) := by
  obtain ⟨a,d,b⟩ := ok.physical z clear still conf q
  exact ⟨a,b,fun j m => ⟨_,_,d.relays j m,d.detectors j m,decoded ok⟩⟩

end Pinwheel.Collective.Flow.Fee
