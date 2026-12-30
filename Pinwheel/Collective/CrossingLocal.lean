import Pinwheel.Collective.CrossingScale

/-! If both parties must know the result, even independent local decoders
cannot avoid a constant answer on each reachable leaf rectangle. -/
namespace Pinwheel.Collective.Crossing

open Conversation
open Classical

variable {X : Type} {m n p q d : Nat} {fs : List (X → Bool)}
open Layers

variable {A B : Type} {u : Tree A B} {s : Bool}

def Also : Tree A B → (A → Prop) → (B → Prop) → Prop
  | .finish f, p, q => ∃ h : B → Bool, ∀ x y, p x → q y → f x = h y
  | .ask send l r, p, q =>
    Also l (fun a => p a ∧ send a = false) q ∧ Also r (fun a => p a ∧ send a) q
  | .reply send l r, p, q =>
    Also l p (fun b => q b ∧ send b = false) ∧ Also r p (fun b => q b ∧ send b)

variable {p : A → Prop} {q : B → Prop}

theorem Public.also (ok : Public u) (p : A → Prop) (q : B → Prop) : Also u p q := by
  induction u generalizing p q
  · rename_i f; by_cases has : ∃ a, p a
    · obtain ⟨a,_⟩ := has; exact ⟨fun _ => f a,fun x _ _ _ => ok x a⟩
    exact ⟨fun _ => false,fun a _ mem _ => False.elim (has ⟨a,mem⟩)⟩
  all_goals rename_i send l r ih jh; rw [Public] at ok; rw [Also]; exact ⟨ih ok.1 _ _,jh ok.2 _ _⟩

theorem Also.relabel (ok : Also u p q) : ∃ v : Tree A B, Public v ∧ u.depth = v.depth ∧
    ∀ x y, p x → q y → u.read y x = v.read y x := by
  induction u generalizing p q
  · rename_i f; obtain ⟨h,agree⟩ := ok; by_cases has : ∃ b, q b
    · obtain ⟨b,hit⟩ := has; exact ⟨.finish (fun _ => h b), fun _ _ => rfl,rfl,fun a _ m _ => agree a b m hit⟩
    exact ⟨.finish (fun _ => false),fun _ _ => rfl,rfl,fun _ b _ mem => False.elim (has ⟨b,mem⟩)⟩
  all_goals rename_i send l r ih jh; rw [Also] at ok
  all_goals obtain ⟨l',a,h,left⟩ := ih ok.1; obtain ⟨r',b,k,right⟩ := jh ok.2
  · refine ⟨.ask send l' r',⟨a,b⟩,by rw [Tree.depth,Tree.depth,h,k],?_⟩
    intro x y hit inside; cases bit : send x
    · simpa [Tree.read,bit] using left x y ⟨hit,bit⟩ inside
    simpa [Tree.read,bit] using right x y ⟨hit,bit⟩ inside
  refine ⟨.reply send l' r',⟨a,b⟩,by rw [Tree.depth,Tree.depth,h,k],?_⟩
  intro x y hit inside; cases bit : send y
  · simpa [Tree.read,bit] using left x y hit ⟨inside,bit⟩
  simpa [Tree.read,bit] using right x y hit ⟨inside,bit⟩

def Both (t : Tree A B) := Also t (fun _ => True) (fun _ => True)

namespace Layers

variable {g : Layers m} {l : List (g.via n).Offer}

theorem Book.both (book : (g.via n).Book l) (many : 1 < l.length) :
    (∃ t : (g.via n).Dialog, (g.via n).Solves t ∧ Both t ∧ t.depth = bits l.length+1) ∧
    ∀ t : (g.via n).Dialog, (g.via n).Solves t → Both t → bits l.length+1 ≤ t.depth := by
  obtain ⟨⟨t,yes,eq,publicTree⟩,min⟩ := book.optimal many true
  refine ⟨⟨t,yes,(publicTree rfl).also _ _,eq⟩,?_⟩; intro u correct paired
  obtain ⟨v,constant,same,h⟩ := Also.relabel paired; rw [same]
  apply min v _ (fun _ => constant); intro y x; rw [← h x y trivial trivial]; exact correct _ _

theorem common :
    (∃ t : test.Dialog, test.Solves t ∧ Both t ∧ t.depth = 5761) ∧
    ∀ t : test.Dialog, test.Solves t → Both t → 5761 ≤ t.depth := by
  obtain ⟨u,ok,_⟩ := test.catalogue; obtain ⟨big,eq⟩ := saturated ok
  have cost := Book.both (g := (rings 15 16 11).via 16) (n := 15) ok big
  rw [show 5761 = bits u.length+1 by rw [eq]]; exact cost

end Layers

end Pinwheel.Collective.Crossing
