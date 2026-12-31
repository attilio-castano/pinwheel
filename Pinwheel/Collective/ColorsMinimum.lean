import Pinwheel.Collective.ColorsTies

/-! Exact witness lengths even when alternative programs may pay
an arbitrary common surcharge or omit the closing miss. -/
namespace Pinwheel.Collective.Colors

open Retry
open Cycle (on off)

variable {n k m d r q : Nat} {u v z : List Bool}
variable {a b w t : Word n} {x y : SetOf n}
variable {e f g : Flag n} {i j l s : SetOf n}
open Five (Maximal sub Increasing Triangle Two)
variable {F : SetOf n → Bool} {G H : SetOf n → Nat} {c : Int}

def Relative (k d : Nat) (F : SetOf n → Bool) (w : Word n) :=
  ∀ x, Returns k (read w x) ∧
    turns k w x = turns k w empty + if F x then d else 0

def Best (k d : Nat) (F : SetOf n → Bool) (m : Nat) :=
  (∃ w, w.length = m ∧ Exact k d F w) ∧
  ∀ v, Relative k d F v → m ≤ v.length

theorem Exact.relative (lo : F empty = false) (ex : Exact k d F w) : Relative k d F w := by
  intro x
  refine ⟨(ex x).1,?_⟩
  have eq : turns k w empty = 0 := (ex.dry lo).2
  rw [eq,Nat.zero_add]
  exact (ex x).2

theorem Relative.count (hk : 3 ≤ k) (h : Relative k d F w) (x : SetOf n) :
    total k (read w x) = total k (read w empty) + if F x then d else 0 := by
  rw [budget hk (h x).1,budget hk (h empty).1,width,width,← turns,← turns,
    (h x).2,Nat.add_assoc]

theorem Relative.trim (hk : 3 ≤ k) (h : Relative k d F w) :
    ∃ v, v.length ≤ w.length ∧ Exact k d F v := by
  obtain ⟨v,a,_⟩ := Colors.trim hk w
  refine ⟨v,by rw [a.width]; omega,fun x => ⟨(a.returns x).mp (h x).1,?_⟩⟩
  have g := h x
  have := a.price x
  change turns k v x = _
  omega

theorem lower (hk : 3 ≤ k) (m : Nat) (le : ∀ w, Exact k d F w → m ≤ w.length)
    (w : Word n) (r : Relative k d F w) : m ≤ w.length := by
  obtain ⟨v,short,ex⟩ := r.trim hk
  exact Nat.le_trans (le v ex) short

theorem singleLength (hk : 3 ≤ k) (hi : F full = true) (a : Single F) (d : Nat) :
    Best k d F ((k+1)*d) := by
  refine ⟨⟨List.replicate ((k+1)*d) ⟨F,a⟩,by simp,?_⟩,lower hk _ (fun _ x => x.minimum hi)⟩
  intro x
  simp only [read,List.map_replicate]
  cases F x
  · have dry (m : Nat) : Quiet k (off m) := by
      induction m
      · exact ⟨multiples hk 0,by simp [off,laps]⟩
      rename_i m ih
      rw [off,List.replicate_succ]
      exact Quiet.miss hk ih
    exact dry _
  exact whole hk _

theorem relativeIff (hk : 3 ≤ k) : Relative k d F w ↔
    ∀ x, Returns k (read w x) ∧
      total k (read w x) = total k (read w empty) + if F x then d else 0 := by
  constructor
  · exact fun h x => ⟨(h x).1,h.count hk x⟩
  intro h x
  refine ⟨(h x).1,?_⟩
  have eq := (h x).2
  rw [budget hk (h x).1,budget hk (h empty).1,width,width,← turns,← turns,Nat.add_assoc] at eq
  exact Nat.add_left_cancel eq

theorem Delivers.exact (h : Delivers k d F w) : Exact k d F (w++[const false]) := by
  intro x
  rw [seq]
  exact h x

theorem dualLength (hk : 3 ≤ k) (hd : 0 < d) (hi : F full = true)
    (two : Two F) (no : ¬Single F) : Best k d F ((k+1)*d+1) := by
  refine ⟨?_,lower hk _ (fun _ x => x.dualWidth hk hd hi no)⟩
  obtain ⟨a,b,eq⟩ := two
  obtain ⟨len,ok⟩ := dualRule hk hd a b
  rw [funext eq]
  exact ⟨_,by simp [len],ok.exact⟩

theorem threeLength (hk : 3 ≤ k) (hd : 0 < d) (hi : F full = true)
    (three : Three F) (price : threshold k ≤ d) (t : Triangle F) : Best k d F ((k+1)*d+3) := by
  refine ⟨?_,lower hk _ (fun _ x => x.triangleWidth hk hd hi t)⟩
  obtain ⟨a,b,c,eq⟩ := three
  obtain ⟨w,len,ok⟩ := tripleCost hk price (gate a) (gate b) (gate c)
  rw [funext eq]
  exact ⟨_,by simp [len],ok.exact⟩

theorem leastWidth (hk : 3 ≤ k) (hd : 0 < d) (lo : F empty = false)
    (hi : F full = true) (pr : Premium k d F) :
    (Single F ∧ Best k d F ((k+1)*d)) ∨
    (¬Single F ∧ ¬Triangle F ∧ Best k d F ((k+1)*d+1)) ∨
    (Triangle F ∧ Best k d F ((k+1)*d+3)) := by
  by_cases one : Single F
  · exact Or.inl ⟨one,singleLength hk hi one d⟩
  have inc := pr.increasing hd
  by_cases t : Triangle F
  · obtain ⟨i,j,l,three⟩ := threeLosses inc t
    obtain ⟨w,sep,_⟩ := pr.block hk hd lo hi
    exact Or.inr (Or.inr ⟨t,threeLength hk hd hi (three.rule hk inc sep)
      (triangleCost hk hd lo t pr) t⟩)
  exact Or.inr (Or.inl ⟨one,t,dualLength hk hd hi (Five.twoMasks inc lo t) one⟩)

end Pinwheel.Collective.Colors
