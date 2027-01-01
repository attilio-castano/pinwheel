import Pinwheel.Collective.SwitchOptimal
import Pinwheel.Collective.SelfClockRead

/-! Vote on an entire transformation by repeating only its public edit mask. -/
namespace Pinwheel.Collective.Switch

open SelfClock

variable {K i j a b n r t s f k x y z : Nat}
  {u v q : Option Nat} {c d : Frame} {w l : List Frame}
  {xs : List Nat} {g : Nat → Nat}
  {p l₁ l₂ : Script}
  {ys zs : List Nat}

def lowB (c d : Frame) (j : Nat) := c.gate j && !d.gate j
def lowY (c d : Frame) (j : Nat) := !c.drive j && d.drive j

def resolve (voters : List Bool) (c d : Frame) : Frame :=
  ⟨fun j => c.gate j && !(voters.any fun b => b && lowB c d j),
   fun j => c.drive j || (voters.any fun b => b && lowY c d j)⟩

def choose (voters : List Bool) (p : Script) := p.map fun z => resolve voters z.1 z.2

variable {votes : List Bool}

theorem distribute (votes : List Bool) (b : Bool) :
    (votes.any fun v => v && b) = (votes.any id && b) := by
  cases b
  · simp
  · simp
    rfl

theorem overlay (h : Pull c d) (votes : List Bool) :
    resolve votes c d = if votes.any id then d else c := by
  unfold resolve
  cases e : votes.any id
  · simp [distribute,e]
  · simp only [distribute,e,Bool.true_and,if_true]
    cases d
    rename_i gate drive
    congr 1
    · funext i
      have u := (h i).1
      unfold lowB
      simp only at u ⊢
      cases x : c.gate i <;> cases y : gate i <;> simp [x,y] at u ⊢
    · funext i
      have u := (h i).2.1
      unfold lowY
      simp only at u ⊢
      cases x : c.drive i <;> cases y : drive i <;> simp [x,y] at u ⊢

theorem charged (h : Pull c d) (j : Nat) :
    edit c d j = (lowB c d j || lowY c d j) ∧ (lowB c d j && lowY c d j) = false := by
  have b := h j
  unfold edit lowB lowY
  cases a : c.gate j <;> cases e : d.gate j <;> cases f : c.drive j <;>
    cases g : d.drive j <;> simp [a,e,f,g] at b ⊢

theorem chosen (h : Passive p) (votes : List Bool) :
    choose votes p = if votes.any id then right p else left p := by
  unfold choose
  cases e : votes.any id
  · simp only [Bool.false_eq_true,if_false,left]
    apply List.map_congr_left
    intro z hz
    simp [overlay (h z hz),e]
  · simp only [if_true,right]
    apply List.map_congr_left
    intro z hz
    simp [overlay (h z hz),e]

theorem Choice.run (a : Choice K p i j) (safe : Passive p) (votes : List Bool) :
    Maps K (choose votes p) i (if votes.any id then j else i) (fee i j) := by
  rw [chosen safe]
  split
  · exact a.2
  · exact a.1

theorem Choice.reply {a W : Nat} {pr : Program.StreamingReady.Program}
    {h : Pipeline.Execution a pr} {cfg : Cycle.Profile}
    (task : Choice K p i j) (safe : Passive p)
    (bus : Bus K W cfg h f (fill i :: choose votes p))
    (hi : i < K) (hj : j < K) (on : Sink.On cfg h f Sink.idle (p.length+2))
    (serve : ∀ u, f+cfg.stride+p.length*cfg.stride ≤ u →
      u < f+cfg.stride+p.length*cfg.stride+2*cfg.stride → cfg.matchAt h u = true)
    (halt : pr.fetch 1 = some .halt) :
    ∃ t, Reply h t ∧
      readback cfg (left p) f W t = (if votes.any id then j else i, fee i j) := by
  have bound : (if votes.any id then j else i) < K := by split <;> assumption
  have a := task.run safe votes
  have e : (choose votes p).length = p.length := by simp [choose]
  have limit : fee i j + 1 ≤ 2 := by unfold fee; split <;> omega
  have tail : ∀ u, origin cfg (choose votes p) f ≤ u → u < origin cfg (choose votes p) f +
      (fee i j+1)*cfg.stride → cfg.matchAt h u = true := by
    simp only [origin,e]
    intro u lo high
    exact serve u lo (Nat.lt_of_lt_of_le high (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ limit) _))
  have fall := a.reply bus hi bound (by rwa [e]) tail halt
  refine ⟨_,fall,?_⟩
  obtain ⟨line,_⟩ := bus
  have ok := decode (w:=choose votes p) (f:=f) (r:=fee i j) line.size
    (Nat.lt_of_succ_lt line.width) bound
  simpa [readback,origin,e,left] using ok

end Pinwheel.Collective.Switch
