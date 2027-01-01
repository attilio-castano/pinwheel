import Pinwheel.Collective.CancelMeasure

/-! Recover an explicit one-pair order with bounded work. The equality of the stored and residual counts is the only selection test. -/
namespace Pinwheel.Collective.Cancel

open Duplex (Action Offer Pair States full play vote next total empty stop stamp)
open Inhibit (Group)
open Handshake (free duel accept)

variable {ι : Type} {u : Action ι} {w v : List (Action ι)} {s : States ι}
  {g xs ys zs : List ι} {x y z i j : ι} {n m t : Nat}

variable {f : Request ι} {r d : Seen ι}

variable [DecidableEq ι]

theorem once (m : mirror r) (ne : x ≠ y) (k : degree xs r x y = score w xs x y) :
    peel xs (score w xs) r (single x y) := by
  intro i _ j _ _ _ hit
  rcases (contact ne).mp hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact k
  exact (m.degree _ _ _).trans (k.trans (symmetry _ _ _ _))

theorem certify (h : Small w xs) (a : mirror r) (q : frontier xs w r)
    (le : remaining xs r ≤ n) :
    ∃ v, basic xs v ∧ checks xs (score w xs) r v ∧ v.length ≤ n := by
  induction n generalizing r
  · by_cases m : done xs r
    · exact ⟨[],by simp [basic],m,Nat.le_refl _⟩
    obtain ⟨x,p,y,c,d,t,_⟩ := noStall h q m
    have j := decreases (u:=single x y) (xs:=xs) a
      ⟨x,p,y,c,d,t,(contact d).mpr (.inl ⟨rfl,rfl⟩)⟩
    omega
  rename_i n ih
  by_cases m : done xs r
  · exact ⟨[],by simp [basic],m,Nat.zero_le _⟩
  obtain ⟨x,p,y,c,d,t,e⟩ := noStall h q m
  have k := once a d e
  have j := decreases (u:=single x y) (xs:=xs) a
    ⟨x,p,y,c,d,t,(contact d).mpr (.inl ⟨rfl,rfl⟩)⟩
  obtain ⟨v,b,g,cost⟩ := ih (a.step _) (q.step ((testCut h q).mpr k)) (by omega)
  refine ⟨single x y::v,?_,⟨k,g⟩,Nat.succ_le_succ cost⟩
  intro u z
  rcases List.mem_cons.mp z with rfl|z
  · exact ⟨_,p,_,c,d,rfl⟩
  exact b _ z

theorem recognition (c : ι → ι → Nat) (xs : List ι) :
    (∃ w, Small w xs ∧ ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → c i j = score w xs i j) ↔
    ∃ v, basic xs v ∧ checks xs c noneSeen v ∧ v.length ≤ Admit.edges xs.length := by
  constructor
  · rintro ⟨w,h,e⟩
    obtain ⟨v,b,k,len⟩ := certify h (r:=noneSeen) (fun _ _ => Iff.rfl) (frontier.base _ _)
      (Nat.le_of_eq (remaining_init xs))
    refine ⟨v,b,?_,len⟩
    suffices all : ∀ r, checks xs (score w xs) r v → checks xs c r v from all _ k
    clear b k len
    induction v
    · exact fun r z => z
    rename_i u v ih
    intro r a
    refine ⟨?_,ih _ a.2⟩
    intro i p j q d no t
    rw [e i p j q d]
    exact a.1 i p j q d no t
  rintro ⟨v,b,k,_⟩
  exact ⟨_,realizes b k⟩

end Pinwheel.Collective.Cancel
