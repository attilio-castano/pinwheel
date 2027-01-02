import Pinwheel.Collective.PoolingMatch

/-! Realize any choice of first options. An early observation
reads the grant. A late one reads the demand on just the
chosen lane. All other lanes use the early observation alone. -/
namespace Pinwheel.Collective.Pooling

open Classical Crossing

variable {I : Type} {n k m t r : Nat}
variable {x y z : Plan n k m} {i : Fin n} {b : Fin k} {a : Fin m}
variable {e : Plan n k m → I → Nat}

variable (first : Fin n → Fin k → Fin m)

def height (s : Point n k m) := if s.2.2 = first s.1 s.2.1 then 2 else 1

noncomputable def offer (x : Plan n k m) (s : Point n k m) :=
  if s.2.2 = first s.1 s.2.1 then level (x.ask s.1 s.2.1) (x.grant s.1 s.2.1 s.2.2)
  else bit (x.grant s.1 s.2.1 s.2.2)

def place : Key n k m → Mark (height first)
  | (i,b,none) => ⟨(i,b,first i b),⟨0,by simp [height]⟩⟩
  | (i,b,some a) => ⟨(i,b,a),⟨if a = first i b then 1 else 0,by
        simp only [height]; split <;> decide⟩⟩

theorem place.all : Function.Surjective (place first) := by
  rintro ⟨⟨i,b,a⟩,⟨v,small⟩⟩
  simp only [height] at small
  by_cases eq : a = first i b
  · subst a
    by_cases zero : v = 0
    · subst v; exact ⟨(i,b,none),rfl⟩
    have : v = 1 := by simp at small; omega
    subst v
    exact ⟨(i,b,some (first i b)),by simp [place]⟩
  have : v = 0 := by simp [eq] at small; omega
  subst v
  exact ⟨(i,b,some a),by simp [place,eq]⟩

theorem offer.bound : Bounded (offer first) (height first) := by
  rintro x ⟨i,b,a⟩
  simp only [offer,height,level,bit]
  split <;> grind

theorem offer.early (x : Plan n k m) (s : Point n k m) :
    height first s ≤ offer first x s ↔ x.grant s.1 s.2.1 s.2.2 := by
  unfold height offer level bit
  grind

theorem offer.late (x : Plan n k m) (i : Fin n) (b : Fin k) :
    1 ≤ offer first x (i,b,first i b) ↔ x.ask i b := by
  have sub : x.grant i b (first i b) → x.ask i b := fun h => x.includes h
  simp only [offer,level,bit,if_true]
  grind

theorem offer.flags (u : Key n k m) :
    1 ≤ expand (height first) (offer first) x (place first u) ↔ has x u := by
  rw [expand.on]
  rcases u with ⟨i,b,_|a⟩
  · exact late first x i b
  have test := early first x (i,b,a)
  simp only [place,has,Nat.lt_iff_add_one_le]
  simp only [height] at test
  split <;> split at test <;> first | contradiction | exact test

theorem offer.uses : Few (fun _ : Mark (height first) => True) (n*k*(m+1)) := by
  exact Pairs.cover (keys n k m) (place first) (fun y _ => place.all first y)

theorem offer.emb : Embeds (offer first) incl := by
  intro x y
  constructor
  · rintro sub ⟨j,c,o⟩
    unfold offer
    split
    · exact level.le (sub.1 _ _) (sub.2 _ _ _)
    exact bit.le.mpr (sub.2 _ _ _)
  intro codes
  constructor
  · exact fun i b on => (late first y i b).mp (Nat.le_trans ((late first x i b).mpr on) (codes _))
  exact fun i b a on => (early first y (i,b,a)).mp
    (Nat.le_trans ((early first x (i,b,a)).mpr on) (codes _))

end Pinwheel.Collective.Pooling
