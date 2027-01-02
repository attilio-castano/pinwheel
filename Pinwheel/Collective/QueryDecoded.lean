import Pinwheel.Collective.QueryTransfer

/-! The passive width with unrestricted decoding depends only on the number
of essential rows. First give exact bounds when every row matters. -/
namespace Pinwheel.Collective.Query

open Classical Pooling

variable {A I : Type} {n k m : Nat} {f : Rows n → A}
variable {p s : Rows n} {i j : Fin n} {b c : Fin k} {a : Fin m}
variable {x y z : Chart f k m}
variable {u v : Chart f k m → Prop} {e : Chart f k m → I → Nat} {r t : Nat}

def flag (x : Chart f k m) : Key n k m → Prop
  | (j,c,none) => x.ask j c
  | (j,c,some o) => x.grant j c o

noncomputable def bits (x : Chart f k m) (u : Key n k m) := bit (flag x u)

noncomputable def pulses (a : Fin m) (x : Chart f k m) (l : Point n k m) :=
  level (x.ask l.1 l.2.1 ∧ l.2.2 = a) (x.grant l.1 l.2.1 l.2.2)

theorem bits.embed : Embeds (bits (f := f) (k := k) (m := m)) below := by
  intro x y
  constructor
  · rintro sub ⟨i,b,_|a⟩
    · exact bit.le.mpr (sub.1 i b)
    exact bit.le.mpr (sub.2 i b a)
  intro code
  exact ⟨fun i b => bit.le.mp (code (i,b,none)),fun i b a => bit.le.mp (code (i,b,some a))⟩

theorem pulses.embed (a : Fin m) : Embeds (pulses (f := f) (k := k) a) below := by
  intro x y
  constructor
  · rintro sub ⟨i,b,c⟩
    exact level.le (fun h => ⟨sub.1 i b h.1,h.2⟩) (sub.2 i b c)
  intro code
  refine ⟨?_,fun i b o => level.top (code (i,b,o))⟩
  intro i b h
  have up := level.pass (code (i,b,a)) (fun v => ⟨y.includes v,rfl⟩)
  exact (up ⟨h,rfl⟩).1

theorem binary (all : Essential f) (two : 2 ≤ k) :
    Budget f k m 2 r false ↔ n*k*(m+1) ≤ r := by
  refine ⟨fun h => (Pooling.decoded2 two).mp (h.transfer all),?_⟩
  intro room
  refine ⟨_,bits,fit (keys _ _ _) room,?_,enough bits.embed,by simp⟩
  intro x u
  unfold bits bit
  split <;> decide

theorem timed (all : Essential f) (two : 2 ≤ k) (pos : 0 < m) (tall : 3 ≤ t) :
    Budget f k m t r false ↔ n*k*m ≤ r := by
  refine ⟨fun h => (Pooling.decoded two pos tall).mp (h.transfer all),?_⟩
  intro room
  refine ⟨_,pulses ⟨0,pos⟩,fit (points _ _ _) room,?_,enough (pulses.embed _),by simp⟩
  exact fun _ _ => Nat.lt_of_lt_of_le (level.bound _ _) tall

end Pinwheel.Collective.Query
