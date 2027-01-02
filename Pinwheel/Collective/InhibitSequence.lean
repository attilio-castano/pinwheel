import Pinwheel.Collective.InhibitSlot

/-! Composition with exact charges. At a boundary both counters still have a positive reserve. -/
namespace Pinwheel.Collective.Inhibit

open Program.StreamingReady Pipeline Cycle Sink

variable {ι : Type} {a t n j : Nat}
  {b : Board a ι} {g : Group ι} {s : States ι} {u : Command ι} {i : ι}
  {r d : Counter ι} {w v : List (Command ι)}

structure Summary (ι : Type) where
  finish : States ι
  words : List Bool
  relayHits : Counter ι
  detectorHits : Counter ι

def play (g : Group ι) (s : States ι) : List (Command ι) → Summary ι
  | [] => ⟨s,[],fun _ => 0,fun _ => 0⟩
  | u::w =>
    let v := play g (next g u s) w
    ⟨v.finish,yes g u s :: v.words,creditR u s v.relayHits,creditD g u s v.detectorHits⟩

def connect (b : Board a ι) (g : Group ι) (t : Nat) : List (Command ι) → Prop
  | [] => True
  | u::w => Wired b g t u ∧ connect b g (t+12) w

def observed (b : Board a ι) (g : Group ι) (t : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => bus b g (t+4) :: observed b g (t+12) n

def watch (b : Board a ι) (g : Group ι) (s : States ι) (t : Nat) : List (Command ι) → Prop
  | [] => True
  | u::w => Seen b g t u s ∧ watch b g (next g u s) (t+12) w

def plus (r d : Counter ι) : Counter ι := fun i => r i+d i

def chain (p q : Summary ι) : Summary ι :=
  ⟨q.finish,p.words ++ q.words,plus p.relayHits q.relayHits,plus p.detectorHits q.detectorHits⟩

theorem concat (g : Group ι) (s : States ι) (w v : List (Command ι)) :
    play g s (w++v) = chain (play g s w) (play g (play g s w).finish v) := by
  induction w generalizing s
  · simp [chain,play]
    unfold plus
    simp
  · rename_i u w ih
    simp [play,ih,chain,funext_iff,plus,creditR,creditD,Nat.add_assoc]

theorem observes (z : watch b g s t w) : observed b g t w.length = (play g s w).words := by
  induction w generalizing s t
  · rfl
  · rename_i u w ih
    obtain ⟨a,tail⟩ := z
    simp [observed,a.answer,ih tail,play]

theorem perform (z : connect b g t w)
    (warm : Ready b g t s (plus (play g s w).relayHits r) (plus (play g s w).detectorHits d))
    (fr : ∀ i ∈ g, 0 < r i) (fd : ∀ i ∈ g, 0 < d i) :
    Ready b g (t+12*w.length) (play g s w).finish r d ∧ watch b g s t w := by
  induction w generalizing s t
  · unfold plus at warm
    simpa [play,watch] using warm
  rename_i u w ih
  obtain ⟨a,tail⟩ := z
  let x := play g (next g u s) w
  have e : Ready b g t s (creditR u s (plus x.relayHits r))
      (creditD g u s (plus x.detectorHits d)) := by
    simp only [play] at warm
    unfold plus creditR creditD at *
    simpa [x,Nat.add_assoc] using warm
  obtain ⟨go,first⟩ := execute a e (fun i key => Nat.add_pos_right _ (fr i key))
    (fun i key => Nat.add_pos_right _ (fd i key))
  obtain ⟨endAt,seen⟩ := ih tail go
  refine ⟨?_,first,seen⟩
  simpa [Nat.mul_succ,play,Nat.add_assoc,Nat.add_comm 12] using endAt

end Pinwheel.Collective.Inhibit
