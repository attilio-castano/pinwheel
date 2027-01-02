import Pinwheel.Collective.SingleBusIntervals

/-! Fixed waveform geometry. A sample can name an answer bit or a
fixed idle level. With exactly as many bits as addresses, every clock
of a given input window must name the same bit. Even a different
permutation of the answers cannot rescue a split window. -/
namespace Pinwheel.Collective.SingleBus

namespace Storage
open Intervals

variable {n k r z : Nat} {pos : Fin n → Nat} {code : Nat → Option (Fin k)}

def CanStore (pos : Fin n → Nat) (r : Nat) (code : Nat → Option (Fin k)) :=
  ∀ f : Fin n → Bool, ∃ word : Fin k → Bool, ∀ x, ∀ z ≤ r,
    ((code (pos x + z)).map word).getD true = f x

theorem CanStore.live (ok : CanStore pos r code) (x : Fin n) (hz : z ≤ r) :
    ∃ i, code (pos x+z) = some i := by
  obtain ⟨w,f⟩ := ok (fun _ => false)
  have a := f x z hz
  cases e : code (pos x+z)
  · simp [e] at a
  exact ⟨_,rfl⟩

theorem CanStore.same (ok : CanStore pos r code) {x y : Fin n} (hz : z ≤ r)
    (e : code (pos x+z) = code (pos y)) : x = y := by
  obtain ⟨w,f⟩ := ok (fun a => decide (a=y))
  have p := f x z hz
  rw [e,← Nat.add_zero (pos y),f y 0 (Nat.zero_le _)] at p
  simpa [eq_comm] using p

theorem CanStore.assign (ok : CanStore pos r code) :
    ∃ g : Fin n → Fin k, Function.Injective g ∧ ∀ x, code (pos x) = some (g x) := by
  obtain ⟨g,at0⟩ := Classical.axiomOfChoice (fun x => ok.live x (Nat.zero_le r))
  refine ⟨g,?_,at0⟩
  intro x y e
  exact ok.same (Nat.zero_le r) ((at0 x).trans ((congrArg some e).trans (at0 y).symm))

theorem CanStore.bits (ok : CanStore pos r code) : n ≤ k := by
  obtain ⟨_,inj,_⟩ := ok.assign
  exact size inj

theorem CanStore.rigid {site : Nat → Option (Fin n)} (ok : CanStore pos r site) (i : Fin n) :
    ∃ a, ∀ z ≤ r, site (a+z) = some i := by
  obtain ⟨g,inj,v⟩ := ok.assign
  obtain ⟨x,rfl⟩ := fullImage inj i
  refine ⟨pos x,?_⟩
  intro d hd
  obtain ⟨j,e⟩ := ok.live x hd
  obtain ⟨y,rfl⟩ := fullImage inj j
  rw [e,ok.same hd (e.trans (v y).symm)]

def slotA (i : Fin k) : Fin (2*k) := ⟨2*i.val,by omega⟩
def slotB (i : Fin k) : Fin (2*k) := ⟨2*i.val+1,by omega⟩

structure Layout (k : Nat) where
  start : Fin k → Nat
  low : Fin k → Nat
  high : Fin k → Nat
  site : Nat → Option (Fin (2*k))
  first : ∀ i t, site t = some (slotA i) →
    (start i ≤ t ∧ t < start i + low i) ∨ t = start i + low i + high i
  second : ∀ i t, site t = some (slotB i) →
    start i + low i ≤ t ∧ t < start i + low i + high i

def Layout.ticks (l : Layout k) (i : Fin k) := l.low i + l.high i + 1
def Layout.total (l : Layout k) := ((List.finRange k).map l.ticks).sum

variable {l : Layout k} {x : Fin (2*k) → Nat}

theorem row (ok : CanStore x r l.site) (pos : 0 < r) (i : Fin k) :
    r+1 ≤ l.low i ∧ r+1 ≤ l.high i := by
  obtain ⟨b,v⟩ := ok.rigid (slotB i)
  have b0 := l.second i _ (v 0 (by omega))
  have b1 := l.second i _ (v r (by omega))
  obtain ⟨a,w⟩ := ok.rigid (slotA i)
  have a0 := l.first i _ (w 0 (by omega))
  have a1 := l.first i _ (w (r-1) (by omega))
  have a2 := l.first i _ (w r (by omega))
  omega

theorem total (ok : CanStore x r l.site) (pos : 0 < r) :
    k*(2*(r+1)+1) ≤ l.total := by
  suffices bound : ∀ xs : List (Fin k), xs.length*(2*(r+1)+1) ≤ (xs.map l.ticks).sum from
    by simpa [Layout.total] using bound (List.finRange k)
  intro xs
  induction xs
  · simp
  rename_i i xs ih
  have h := row ok pos i
  rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Layout.ticks]
  omega

theorem six {layout : Layout 32} {p : Address → Nat}
    (ok : CanStore p 12 layout.site) : 864 ≤ layout.total := by
  exact total (l:=layout) (x:=p) ok (by decide)

end Storage

end Pinwheel.Collective.SingleBus
