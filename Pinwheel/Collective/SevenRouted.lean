import Pinwheel.Collective.SevenRoute

/-! The single-bit return with two banks. Use the same histories
and arbitrary per-contact fault as in Machine.Setup.impossible.
Only the receive data source changes. -/
namespace Pinwheel.Collective.Seven.Route

open Program.StreamingReady
open Record (Log Voter Votes Net)

variable {l : Fin 256} {x d : Bool} {n : Nat} {r : Record.State Bool}
  {h : Log Bool} {i j : Voter} {b : Votes}

def raw (r : Record.State Bool) := pair (r false) (r true)

def device (l : Fin 256) (x : Bool) (h : Log Bool) := exec l x (h.map raw)

def net (l : Fin 256) : Net Bool where
  writes i w := bank i = w
  send _ x h _ := (device l x h).pins.enabled[0]
  read _ x h := (device l x h).rx.peek.data[0]

theorem before {g} (short : g.length ≤ l.val+1) : Sampled l d g := by
  induction g
  · trivial
  rename_i w g ih
  rw [List.length_cons] at short
  exact ⟨ih (by omega),fun a => by omega⟩

theorem offer (cert : Schedule l) (ok : Sampled l d (h.map raw)) (i x w) :
    (net l).send i x h w = true ↔ 2 ≤ h.length ∧ h.length ≤ l.val+5 ∧ x = true := by
  change (exec l x (h.map raw)).pins.enabled[0] = true ↔ _
  rw [waveform cert x ok,List.length_map]
  split <;> simp_all

theorem valid (cert : Schedule l) (pos : 1 ≤ l.val) (edge : (net l).Step b j h r)
    (size : h.length = l.val+1) (all : ∀ i, i ≠ j → b i = x) :
    test.matches (raw r) = x := by
  have old : Sampled l false (h.map raw) := before (by simp [size])
  rw [raw,predicate]
  cases x
  · have off : r (!(bank j)) = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      obtain bad|⟨i,own,drive⟩ := (edge _).2 on
      · change bank j = !(bank j) at bad
        cases he : bank j <;> simp [he] at bad
      have good : i ≠ j := by
        change bank i = !(bank j) at own
        intro e
        subst i
        cases he : bank j <;> simp [he] at own
      have yes := ((offer cert old _ _ _).mp drive).2.2
      exact Bool.false_ne_true ((all i good).symm.trans yes)
    cases side : bank j <;> simp [side] at off <;> simp [off]
  have on (w) : r w = true := by
    obtain ⟨i,side,live⟩ := (seven (some j)).witness w
    have good : i ≠ j := Ne.symm (by simpa [failed] using live)
    exact (edge w).1 ⟨i,good,side,(offer cert old _ _ _).mpr ⟨by omega,by omega,all i good⟩⟩
  simp [on]

theorem capture (cert : Schedule l) (pos : 1 ≤ l.val)
    (ok : (net l).Allows b j h) :
    ∃ d, Sampled l d (h.map raw) ∧
      (l.val+1 < h.length → ∀ x, (∀ i, i ≠ j → b i = x) → d = x) := by
  induction ok
  · exact ⟨false,True.intro,by simp⟩
  rename_i g r prev edge ih
  obtain ⟨d,pat,agree⟩ := ih
  by_cases now : g.length = l.val+1
  · exact ⟨test.matches (raw r),⟨before (by simp [now]),fun _ => rfl⟩,
      fun _ _ all => valid cert pos edge now all⟩
  refine ⟨d,⟨pat,fun eq => (now (by simpa using eq)).elim⟩,?_⟩
  intro long
  exact agree (by rw [List.length_cons] at long; omega)

theorem receive (cert : Schedule l) (ok : Sampled l d (h.map raw))
    (late : l.val+6 ≤ h.length) (i x) :
    Answer (device l x h) d ∧ (net l).read i x h = d := by
  have done : Answer (device l x h) d := doneBy cert x ok (by simpa using late)
  refine ⟨done,?_⟩
  change (device l x h).rx.peek.data[0] = d
  rw [done.2.2.2.1]
  change (if d then (1 : BitVec 32) else 0).getLsbD 0 = d
  cases d <;> rfl

theorem success (cert : Schedule l) (pos : 1 ≤ l.val) (late : l.val+6 ≤ n) :
    (net l).Works n ∧ ∀ b j h, (net l).Allows b j h → h.length = n →
    ∃ d, ∀ i, i ≠ j → Answer (device l (b i) h) d := by
  constructor
  · constructor
    · intro b j h ok size i k _ _
      obtain ⟨d,pat,_⟩ := capture cert pos ok
      have reads := receive cert pat (by omega)
      exact (reads _ _).2.trans (reads _ _).2.symm
    intro b j h ok size x votes i _
    obtain ⟨d,pat,agree⟩ := capture cert pos ok
    exact (receive cert pat (by omega) _ _).2.trans (agree (by omega) x votes)
  intro b j h ok size
  obtain ⟨d,pat,_⟩ := capture cert pos ok
  exact ⟨d,fun i _ => (receive cert pat (by omega) i _).1⟩

abbrev Signal := Nat → BitVec 2

def history (p : Signal) : Nat → List (BitVec 2)
  | 0 => []
  | t+1 => p t :: history p t

def low (l : Fin 256) (x : Bool) (p : Signal) (delay : Nat) :=
  (exec l x (history p (l.val+1-delay))).pins.enabled[0]

theorem track (l : Fin 256) (p t) :
    (history p t).length = t ∧ Sampled l (test.matches (p (l.val+1))) (history p t) := by
  induction t
  · exact ⟨rfl,True.intro⟩
  rename_i t ih
  refine ⟨by simp [history,ih.1],ih.2,?_⟩
  rw [ih.1]
  exact fun e => by rw [e]

theorem arrives (cert : Schedule l) (x p delay) (slack : delay < l.val) :
    low l x p delay = x := by
  obtain ⟨len,ok⟩ := track l p (l.val+1-delay)
  have time : 2 ≤ l.val+1-delay ∧ l.val+1-delay ≤ l.val+5 := by omega
  rw [low,waveform cert x ok,len]
  cases x <;> simp [time]

theorem settled (cert : Schedule l) (b : Votes) (f : Option Voter)
    (p : Voter → Signal) (hostile : Bool) (delay : Voter → Voter → Nat)
    (bound : ∀ i j, failed f i = false → failed f j = false → delay i j < l.val)
    (tap : ∀ i, failed f i = false → Sample bank (fun j =>
        if failed f j then hostile else low l (b j) (p j) (delay i j))
        (p i (l.val+1))) :
    ∃ d, Valid (failed f) b d ∧ ∀ i, failed f i = false →
      ∀ t, l.val+6 ≤ t → Answer (exec l (b i) (history (p i) t)) d := by
  let sink := fun j => if failed f j then hostile else b j
  have input (i) (hi : failed f i = false) : Sample bank sink (p i (l.val+1)) := by
    have same : (fun j => if failed f j then hostile else low l (b j) (p j) (delay i j)) = sink := by
      funext j
      unfold sink
      cases hj : failed f j
      · exact arrives cert _ _ _ (bound _ _ hi hj)
      rfl
    exact same ▸ tap i hi
  obtain ⟨k,_,good⟩ := (seven f).witness false
  obtain ⟨d,valid,read⟩ := One.comparator f b sink (p k (l.val+1))
    (fun j hj => by simp [sink,hj]) (input k good)
  refine ⟨d,valid,?_⟩
  intro i hi t late
  have eq : test.matches (p i (l.val+1)) = test.matches (p k (l.val+1)) :=
    Bool.eq_iff_iff.mpr ((input i hi).read.trans (input k good).read.symm)
  obtain ⟨len,ok⟩ := track l (p i) t
  rw [← eq.trans (read k good)]
  exact doneBy cert (b i) ok (by omega)

theorem lost (l) (x p) : low l x p l.val = false := by
  unfold low
  rw [show l.val+1-l.val = 1 by omega]
  change (exec l x (history p 1)).pins.enabled.getLsbD 0 = false
  have off : (exec l x (history p 1)).pins = {} := by rfl
  rw [off]
  decide +kernel

theorem two_schedules : (net 1).Works 7 ∧ (net 8).Works 14 := by
  exact ⟨(success early (by decide) (by decide)).1,(success aligned (by decide) (by decide)).1⟩

end Pinwheel.Collective.Seven.Route
