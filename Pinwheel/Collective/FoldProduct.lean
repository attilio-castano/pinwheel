import Pinwheel.Collective.FoldStep

/-! Both private data streams are packed before interaction.
One common gate takes direction and rotation from the public schedule. -/
namespace Pinwheel.Collective.Fold

open Meeting Crossing
open Crossing.Layers

variable {m n t f j k i a b h l d r s : Nat} {I : Type}
    {g : Layout m n I} {c : Control I}

def join (u v : I → Prop) := fun i => u i ∧ v i

def fold (g : Layout m n I) (x : Rail m n) (ref : List (Control I))
    (p q : List (I → Prop)) :=
  (List.zipWith Control.restore ref (List.zipWith join p q)).foldl (phased g) x

variable {p q w : List (Control I)}

theorem Safe.meet {a b : Control I} (u : Safe g a) (v : Safe g b) :
    Safe g (Control.meet a b) := by
  refine ⟨fun i h => ⟨u.1 i h.1,v.1 i h.2⟩,?_⟩
  intro i k ab ba same
  obtain ⟨keep,addr⟩ := u.2 i k ab.1 ba.1 same
  exact ⟨⟨keep,(v.2 i k ab.2 ba.2 same).1⟩,addr⟩

theorem restore (c : Control I) (u v : I → Prop) :
    c.restore (join u v) = Control.meet (c.restore u) (c.restore v) := by
  simp [join,Control.restore,Control.meet,and_left_comm,and_assoc]

theorem merged (w : List (Control I)) (u v : List (I → Prop)) :
    List.zipWith Control.restore w (List.zipWith join u v) =
      List.zipWith Control.meet (List.zipWith Control.restore w u) (List.zipWith Control.restore w v) := by
  induction w generalizing u v
  · rfl
  rename_i c w ih; cases u <;> cases v <;> simp [ih,restore]

theorem equal (u : ∀ c ∈ p, Safe g c) (v : ∀ c ∈ q, Safe g c) (x : Rail m n) :
    (List.zipWith Control.meet p q).foldl (phased g) x = g.exec x p q := by
  unfold Layout.exec; induction p generalizing q x
  · rfl
  rename_i a l ih; cases q
  · rfl
  rename_i b r; simp only [List.zipWith_cons_cons,List.foldl_cons]
  rw [((u a (by simp)).meet (v b (by simp))).correct]
  exact ih (fun c m => u c (by simp [m])) (fun c m => v c (by simp [m])) _

theorem equivalent (a : Load w p) (b : Load w q)
    (u : ∀ c ∈ p, Safe g c) (v : ∀ c ∈ q, Safe g c) (x : Rail m n) :
    fold g x w (p.map Control.data) (q.map Control.data) = g.exec x p q := by
  unfold fold; unfold Load at a b
  rw [merged,a,b,equal u v]

theorem regular (x : (rings m n d).Offer) (h : Nat) : ∀ c ∈ g.compile h d x, Safe g c := by
  induction d
  · simp [Layout.compile]
  rename_i d ih; intro c mem
  rw [Layout.compile,List.mem_append,List.mem_append] at mem
  rcases mem with (old|ab)|ba
  · exact ih x.1.1 c old
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ab
    exact ⟨fun _ _ => trivial,fun _ _ _ bad _ => False.elim bad⟩
  obtain ⟨c,inner,rfl⟩ := List.mem_map.mp ba
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp inner
  exact ⟨fun _ bad => False.elim bad,fun _ _ bad => False.elim bad⟩

theorem product (full : g.Covers h) (pos : 0 < h) (x y : (rings m n d).Offer) :
    let streams := fun z => (g.compile h d z).map Control.data
    Layout.answer (fold g (Layout.start m n) (g.compile h d (Layout.pattern m n d))
      (streams x) (streams y)) ↔ (rings m n d).succeeds x y := by
  dsimp only
  rw [equivalent (Layout.compile.load g _ _ x) (Layout.compile.load g _ _ y) (regular x _) (regular y _)]
  exact full.correct pos x y

end Pinwheel.Collective.Fold
