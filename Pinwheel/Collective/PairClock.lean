import Pinwheel.Collective.Feedback

/-! The two-clock feedback model as a consequence of two Ready
step histories. E's high duration can change. Keep the input
of each guard at the pre-edge output of the other. -/
namespace Pinwheel.Collective.Feedback.PairClock

open Cycle Program.StreamingReady Pipeline

def vary (hi : Fin 256) : Profile := {e with hi := hi}

def advance (r : Nat) (s : Joint) (x : Bool) : Joint :=
  ⟨tick 6 s.qc (!x && !s.v), tick r s.qe (!x && s.u),
   s.nextU, s.nextV, c.releases s.qc, e.releases s.qe⟩

def symbol (r : Nat) (s : Joint) (x : Bool) :=
  advance r (advance r (advance r (advance r s x) x) x) false

def execute (r : Nat) (s : Joint) (w : List Bool) := w.foldl (symbol r) s

def samples (r : Nat) (s : Joint) : List Bool → List Bool
  | [] => []
  | x :: xs => s.u :: samples r (symbol r s x) xs

theorem append (r : Nat) (s : Joint) (x y : List Bool) :
    execute r s (x ++ y) = execute r (execute r s x) y := List.foldl_append

structure Pair (a : Nat) (p d : Program) where
  left : Execution a p
  right : Execution a d

def drain (b : Bool) : Pins := if b then {} else held

def level (pins : Pins) := !pins.enabled[0]

def pack (x y : Bool) : BitVec 2 := BitVec.ofNat 2 (x.toNat + 2*y.toNat)

variable {a t k : Nat} {p d : Program} {h : Pair a p d} {hi : Fin 256} {s : Joint} {x : Bool}

def Wired (h : Pair a p d) (t : Nat) (x : Bool) :=
  (h.left.input t).rawInputs = pack x (level (h.right.state t).pins) ∧
  (h.right.input t).rawInputs = pack x (level (h.left.state t).pins)

structure Live (h : Pair a p d) (hi : Fin 256) (t : Nat) (s : Joint) (k : Nat) : Prop where
  left : ∃ n, c.live (h.left.state (t+2)) s.qc n ∧ Enough 6 s.qc n k
  right : ∃ n, (vary hi).live (h.right.state (t+2)) s.qe n ∧ Enough (vary hi).stride s.qe n k
  u : (h.left.state t).pins = drain s.u
  v : (h.right.state t).pins = drain s.v
  nextU : (h.left.state (t+1)).pins = drain s.nextU
  nextV : (h.right.state (t+1)).pins = drain s.nextV


@[simp] theorem resolve : ∀ b, level (drain b) = b := by
  decide +kernel

private theorem left_test : ∀ a b, c.guard.matches (pack a b) = (!a && !b) := by
  decide +kernel

private theorem right_test : ∀ a b, e.guard.matches (pack a b) = (!a && b) := by
  decide +kernel

private theorem once {engine : Execution a p} {profile : Profile} {q n : Nat}
    (st : profile.live (engine.state (t+2)) q n)
    (fuel : Enough profile.stride q n (k+1)) (eq : profile.matchAt engine t = x) :
    ∃ m, profile.live (engine.state (t+1+2)) (tick profile.stride q x) m ∧
      Enough profile.stride (tick profile.stride q x) m k := by
  subst x
  obtain ⟨m, rfl, pos, next⟩ := fuel.step st.2.1 (profile.matchAt engine t)
  exact ⟨m, Profile.advance pos st, next⟩

theorem clocked (ok : Live h hi t s (k+1)) (line : Wired h t x) :
    Live h hi (t+1) (advance (vary hi).stride s x) k := by
  obtain ⟨n, left, fuelC⟩ := ok.left
  obtain ⟨m, right, fuelE⟩ := ok.right
  refine ⟨once left fuelC ?_, once right fuelE ?_, ok.nextU, ok.nextV,
    left.2.2.2.2.2, right.2.2.2.2.2⟩
  · rw [Profile.matchAt, line.1, ok.v, resolve, left_test]
  rw [Profile.matchAt, line.2, ok.u, resolve]
  exact right_test x s.u

def Symbols (h : Pair a p d) (t : Nat) : List Bool → Prop
  | [] => True
  | b :: bs => Wired h t b ∧ Wired h (t+1) b ∧ Wired h (t+2) b ∧
      Wired h (t+3) false ∧ Symbols h (t+4) bs

def read (h : Pair a p d) (t : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => level (h.left.state t).pins :: read h (t+4) n

theorem streamReserved {w : List Bool} (ok : Live h hi t s (k+4*w.length)) (wire : Symbols h t w) :
    Live h hi (t+4*w.length) (execute (vary hi).stride s w) k ∧
    read h t w.length = samples (vary hi).stride s w := by
  induction w generalizing t s
  · exact ⟨ok, rfl⟩
  rename_i b bs ih
  obtain ⟨i0, i1, i2, i3, tail⟩ := wire
  rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc] at ok
  have next := clocked (clocked (clocked (clocked ok i0) i1) i2) i3
  obtain ⟨last, rest⟩ := ih next tail
  rw [List.length_cons, Nat.mul_succ, show t + (4*bs.length+4) = t+4+4*bs.length by omega]
  refine ⟨last, ?_⟩
  rw [read, ok.u, resolve, samples, rest]
  rfl

theorem stream {w : List Bool} (ok : Live h hi t s (4*w.length)) (wire : Symbols h t w) :
    Live h hi (t+4*w.length) (execute (vary hi).stride s w) 0 ∧
    read h t w.length = samples (vary hi).stride s w := by
  exact streamReserved (by simpa using ok) wire

theorem symbols_append (x y : List Bool) :
    Symbols h t (x ++ y) ↔ Symbols h t x ∧ Symbols h (t+4*x.length) y := by
  induction x generalizing t
  · simp [Symbols]
  rename_i b bs ih
  simp only [List.cons_append, Symbols, ih, List.length_cons, Nat.mul_succ,
    show t + (4*bs.length+4) = t+4+4*bs.length by omega, and_assoc]

theorem read_append (i j : Nat) :
    read h t (i+j) = read h t i ++ read h (t+4*i) j := by
  induction i generalizing t
  · simp [read]
  rename_i i ih
  rw [Nat.succ_add, read, ih, read, List.cons_append, Nat.mul_succ,
    show t + (4*i+4) = t+4+4*i by omega]

@[simp] theorem read_length (n : Nat) :
    (read h t n).length = n := by
  induction n generalizing t <;> simp_all [read]

def gate : Guard := {mask := 1, expected := 1}

structure Armed (c : Profile) (engine : Execution a p) (t k : Nat) : Prop where
  row : p.fetch 1 = some c.instruction
  wait : (engine.state (t+2)).current = .driveWait {} gate
  phase : (engine.state (t+2)).phase = .waiting
  pc : (engine.state (t+2)).pc = 0
  fuel : (engine.state (t+2)).remaining.toNat ≥ (k + c.stride - 1)/c.stride+1

private theorem prime {profile : Profile} {engine : Execution a p} {z : Bool}
    (armed : Armed profile engine t k)
    (go : (engine.input t).rawInputs = pack true z) :
    (engine.state (t+4)).pins = {} ∧ (engine.state (t+5)).pins = {} ∧
      ∃ n, profile.live (engine.state (t+4+2)) profile.lo.val n ∧
        Enough profile.stride profile.lo.val n k := by
  have mark : gate.matches (engine.input t).rawInputs = true := by rw [go]; cases z <;> rfl
  have pos : 0 < (engine.state (t+2)).remaining.toNat :=
    Nat.lt_of_lt_of_le (Nat.succ_pos _) armed.fuel
  have ready := Profile.beginStream armed.row armed.wait armed.phase armed.pc rfl pos mark
  obtain ⟨p1, p2, live⟩ := Profile.startup (t := t) ready pos
  refine ⟨p1, p2, _, live, ?_⟩
  exact Nat.le_trans (ceiling _ _ _ (by unfold Profile.stride; omega))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ armed.fuel) _)

theorem start (left : Armed c h.left t k) (right : Armed (vary hi) h.right t k)
    (go : Wired h t true) : Live h hi (t+4) first k := by
  obtain ⟨u, nextU, liveC⟩ := prime left go.1
  obtain ⟨v, nextV, liveE⟩ := prime right go.2
  exact ⟨liveC, liveE, u, v, nextU, nextV⟩

theorem sensor (s : Joint) (w : List Bool) : samples 11 s w = taps s w := by
  induction w generalizing s
  · rfl
  rename_i b bs ih
  exact congrArg (s.u :: ·) (ih (slot s b))

def feed (book : Library) (rs : List Request) :=
  mask (book.offer (rs.map Prod.fst)) (Library.choose (rs.map Prod.snd))

@[simp] theorem feed_length (book : Library) (rs : List Request) :
    (feed book rs).length = 4+32*rs.length := by
  rw [feed, book.combine, List.length_append, book.span]
  rfl

/-- Assume that two TX streams supply X.
The first symbol contributes the launch. For each following
symbol read the pre-edge U at the start of its first raw tick. -/
theorem readState (book : Library) (before after : List Request) (r : Request)
    (left : Armed c h.left t (4*(4 + 32*(before ++ r :: after).length)))
    (right : Armed e h.right t (4*(4 + 32*(before ++ r :: after).length)))
    (go : Wired h t true)
    (wire : Symbols h (t+4) (feed book (before ++ r :: after))) :
    Library.reply (read h (t+4) (4 + 32*(before ++ r :: after).length)) before.length =
      signature (update (before.foldl update 0) r) := by
  rw [← feed_length book] at left right ⊢
  have ready := start (hi := 7) left right go
  have out := (stream ready wire).2
  rw [out]
  exact (congrArg (Library.reply · before.length) (sensor _ _)).trans (book.read before after r)

end Pinwheel.Collective.Feedback.PairClock
