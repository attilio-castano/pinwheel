import Pinwheel.Collective.ColorsFlat

/-! Three rows such that the union of any two is the same set.
If all three words make no turns, a pass on the union must be the
start of a common isolated pair on at least two rows. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}

structure Together (i j l s : SetOf n) : Prop where
  first : unite i j = s
  second : unite i l = s
  third : unite j l = s

theorem Together.atFlag (same : Together i j l s) (g : Flag n) :
    g.val s = (g.val i || g.val j) ∧ g.val s = (g.val i || g.val l) ∧
    g.val s = (g.val j || g.val l) := by
  exact ⟨same.first ▸ g.property i j,same.second ▸ g.property i l,
    same.third ▸ g.property j l⟩

theorem Together.no (same : Together i j l s) (zero : g.val s = false) :
    g.val i = false ∧ g.val j = false ∧ g.val l = false := by
  have := same.atFlag g
  grind

theorem Together.yes (same : Together i j l s) (one : g.val s = true) :
    (g.val i = true ∧ g.val j = true) ∨ (g.val i = true ∧ g.val l = true) ∨
    (g.val j = true ∧ g.val l = true) := by
  have := same.atFlag g
  grind

theorem alignHead (hk : 3 ≤ k) (cover : unite x y = s)
    (p : Quiet k (read (g::w) x)) (q : Quiet k (read (g::w) y))
    (both : g.val x = true ∧ g.val y = true) :
    ∃ f e t, w = f::e::t ∧ f.val s = true ∧ e.val s = false := by
  obtain ⟨f,e,t,rfl,f1,e1⟩ := Quiet.readHead hk p both.1
  obtain ⟨f',e',t',eq,f2,e2⟩ := Quiet.readHead hk q both.2
  obtain ⟨rfl,rfl,rfl⟩ := show f = f' ∧ e = e' ∧ t = t' from by simpa using eq
  exact ⟨f,e,t,rfl,by rw [← cover,f.property,f1,f2]; rfl,
    by rw [← cover,e.property,e1,e2]; rfl⟩

theorem Together.head (hk : 3 ≤ k) (same : Together i j l s)
    (p : Quiet k (read (g::w) i)) (q : Quiet k (read (g::w) j))
    (r : Quiet k (read (g::w) l)) (yes : g.val s = true) :
    ∃ f e t, w = f::e::t ∧ f.val s = true ∧ e.val s = false := by
  rcases same.yes yes with a | b | c
  · exact alignHead hk same.first p q a
  · exact alignHead hk same.second p r b
  exact alignHead hk same.third q r c

theorem afterFlag (hk : 3 ≤ k) (h : Quiet k (read (a ++ g::b) x))
    (no : g.val x = false) : Quiet k (read b x) := by
  apply Quiet.after (u := read a x) hk
  rwa [seq,show read (g::b) x = g.val x :: read b x by rfl,no,
    ← List.singleton_append,← List.append_assoc] at h

theorem Together.combine (hk : 3 ≤ k) (same : Together i j l s)
    (p : Quiet k (read w i)) (q : Quiet k (read w j)) (r : Quiet k (read w l)) :
    Quiet k (read w s) := by
  generalize len : w.length = m
  induction m using Nat.strongRecOn generalizing w
  rename_i m ih
  cases w
  · exact p
  rename_i g w
  cases yes : g.val s
  · obtain ⟨a,b,c⟩ := same.no yes
    have later := ih w.length (by simp at len; omega)
      (afterFlag (a := []) (g := g) hk p a) (afterFlag (a := []) hk q b)
      (afterFlag (a := []) hk r c) rfl
    simpa [read,yes] using Quiet.miss hk later
  obtain ⟨f,e,t,rfl,step,zero⟩ := Together.head hk same p q r yes
  obtain ⟨a,b,c⟩ := same.no zero
  have later := ih t.length (by simp at len; omega)
    (afterFlag (a := [g,f]) (g := e) hk p a) (afterFlag (a := [g,f]) hk q b)
    (afterFlag (a := [g,f]) hk r c) rfl
  simpa [read,yes,step,zero] using Quiet.pair hk later

end Pinwheel.Collective.Colors
