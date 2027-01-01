import Pinwheel.Collective.FlowGrant

/-! Cumulative confirmation, veto, conflict resolution and an optional
selected award. The intermediate requests and awards remain on the sites. -/
namespace Pinwheel.Collective.Flow.Repair

open Duplex
open Screen (Mask nobody everybody enroll)
open Admit (Graph Request)

variable {n j k : Nat} {a r : Request} {b e : Graph}

def code (n : Nat) (a : Request) (b e : Graph) := log n a b ++ priority n e n

def awards (n : Nat) (a : Request) (b e : Graph) := granted n e (retries n a b)

theorem sizes : (group n).length = n+1 ∧ (code n a b e).length = 2*n+1 := by
  simp [group,code,time,priority]
  omega

theorem moved :
    Moves (group n) (forget initial) (code n a b e) (enroll (jobs n (awards n a b e))) := by
  exact recorded.trans assigned

theorem winner :
    awards n a b e j = true ↔ j < n ∧ retries n a b j = true ∧
      ∀ i, awards n a b e i = true → i < j → e j i = false := by
  simp only [awards,granted,decide_eq_true_eq]
  exact Admit.maximal e _ n j

theorem choose (h : j < n) :
    Listen.Gives (group n) (forget initial) (code n a b e)
      (enroll (jobs n (awards n a b e))) (n+1+j) (awards n a b e j) .early := by
  have k := (selected (e:=e) (r:=retries n a b) h).prefix recorded
  rw [time] at k
  exact k

open Program.StreamingReady Pipeline

variable {p r' t : Nat} {board : Inhibit.Board p (Site n)} {u v : Program}
  {meter : Execution p u} {rx : Execution r' v}

theorem sample (h : j < n)
    (d : Listen.Read board meter rx (group n) t (code n a b e) (n+1+j) false .early) :
    Cadence.Sample rx (t+1) (stamp t (2*n+1) (2*n+(awards n a b e j).toNat))
      (awards n a b e j = true) := by
  have l := (choose (a:=a) (b:=b) (e:=e) h).device d
  rw [(sizes (n:=n) (a:=a) (b:=b) (e:=e)).2] at l
  rwa [show 2*n+1+(awards n a b e j).toNat-1 = 2*n+(awards n a b e j).toNat by omega] at l

end Pinwheel.Collective.Flow.Repair
