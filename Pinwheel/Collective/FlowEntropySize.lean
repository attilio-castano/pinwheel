import Pinwheel.Collective.FlowEntropy

/-! Count all schedules of the two small libraries and the full
five-phase action language. The meter cannot supply a missing state. -/
namespace Pinwheel.Collective.Flow.Entropy

open Crossing Colors Screen Duplex

variable {C D : Type} {n k t r : Nat}

theorem pairs : Whole Pair 4 :=
  Query.reindex (Pairs.flags.prod Pairs.flags) (fun x => ⟨x.1,x.2⟩)
    (fun _ _ h => Prod.ext (congrArg Pair.left h) (congrArg Pair.right h))
    (fun x => ⟨(x.left,x.right),rfl⟩)

theorem offers : Whole Offer 3 :=
  ⟨[.silent,.left,.right],by simp,rfl,by intro i; cases i <;> simp⟩

theorem choices : Whole Duo.Choice 3 :=
  ⟨[.early,.cross,.same],by simp,rfl,by intro i; cases i <;> simp⟩

theorem trio (n : Nat) : Few (fun _ : Trio.Cmd (Fin n) => True) (3*2^n) := by
  apply encode_set (offers.prod (Pairs.flags.arrows n)) (fun x => match x.1 with
    | .silent => .P x.2
    | .left => .A x.2
    | .right => .B x.2)
  rintro (m|m|m)
  · exact ⟨(.left,m),rfl⟩
  · exact ⟨(.right,m),rfl⟩
  exact ⟨(.silent,m),rfl⟩

theorem duo (n : Nat) : Few (fun _ : Duo.Cmd (Fin n) => True) (2^n + 3^n) := by
  obtain ⟨p,_,pl,all⟩ := Pairs.flags.arrows n
  obtain ⟨q,_,ql,full⟩ := choices.arrows n
  refine ⟨p.map Duo.Cmd.A ++ q.map Duo.Cmd.vote, by simp [ql,pl], ?_⟩
  rintro (m|m) _ <;> simp [all,full]

theorem physical (n : Nat) : Few (fun _ : Action (Fin n) => True) (4*12^n) := by
  rw [show 12 = 3*4 by rfl,Nat.mul_pow]
  apply encode_set (pairs.prod ((offers.arrows n).prod (pairs.arrows n))) (fun s => ⟨s.2.1,s.2.2,s.1⟩)
  exact fun s => ⟨(s.keep,s.offer,s.drop),rfl⟩

theorem solo_bits : 3*2^n+1 ≤ 2^(n+2) := by
  rw [Nat.pow_add]
  have h : 0 < 2^n := Nat.pow_pos (by decide)
  omega

theorem duo_bits (m : 2 ≤ n) : 2^n+3^n+1 ≤ 2^(n*2) := by
  rw [Nat.mul_comm n 2,Nat.pow_mul]
  change _ ≤ 4^n
  induction m
  · decide
  rename_i n m ih
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
  omega

theorem raw_bits (m : 5 ≤ n) : 4*12^n+1 ≤ 2^(n*4) := by
  rw [Nat.mul_comm n 4,Nat.pow_mul]
  change _ ≤ 16^n
  induction m
  · decide
  rename_i n m ih
  rw [Nat.pow_succ,Nat.pow_succ]
  omega

end Pinwheel.Collective.Flow.Entropy
