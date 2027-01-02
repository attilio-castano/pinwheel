import Pinwheel.Collective.RetryPrice

/-! Complete uniform duration/charge spectrum of the identity.
Every uniformly charged permutation shares the same restriction. -/
namespace Pinwheel.Collective.Retry

open Cycle (off on)

def Fill (k n h : Nat) := ∃ w : List Bool, w.length = n ∧
  ∀ q, q < k → run k q w = q ∧ cost k q w = h

variable {k m n g h a b : Nat} {w : List Bool}

private theorem account (hk : 3 ≤ k) (n : Nat) : (k-1)*n+n = k*n := by
  rw [← Nat.succ_mul,show (k-1).succ = k by omega]

theorem spectrum (hk : 3 ≤ k) (bill : k*h = (k-1)*n + b)
    (le : (k+1)*b ≤ n) :
    ∃ a, n = k*a+(k+1)*b ∧ h = (k-1)*a+k*b := by
  have big := account hk n
  rw [Nat.succ_mul] at le ⊢
  have small : h+b ≤ n := Nat.le_of_mul_le_mul_left (c := k) (by rw [Nat.mul_add]; omega) (by omega)
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le small
  have paid := account hk a
  have units := congrArg (fun x => k*x) e
  simp only [Nat.mul_add] at units
  exact ⟨a,by omega,by omega⟩

theorem prices (hk : 3 ≤ k) (ok : Returns k w) (eq : ∀ q, q < k → cost k q w = h) :
    let b := laps k 0 w
    ∃ a, w.length = k*a+(k+1)*b ∧ h = (k-1)*a+k*b := by
  exact spectrum hk ((same_cost eq).symm.trans (budget hk ok)) (by simpa using lap_bound k 0 w)

theorem Fill.seq (x : Fill k n h) (y : Fill k m g) : Fill k (n+m) (h+g) := by
  obtain ⟨u,len,r⟩ := x
  obtain ⟨v,wide,s⟩ := y
  refine ⟨u++v,by simp [len,wide],fun q lt => ?_⟩
  rw [sum,join,(r q lt).1,(r q lt).2,(s q lt).2]
  exact ⟨(s q lt).1,rfl⟩

theorem Fill.repeat (x : Fill k n h) (b : Nat) : Fill k (n*b) (h*b) := by
  induction b
  · rw [Nat.mul_zero,Nat.mul_zero]
    exact ⟨[],rfl,fun q _ => ⟨rfl,rfl⟩⟩
  rename_i b ih
  rw [Nat.mul_succ,Nat.mul_succ]
  exact ih.seq x

theorem rotation (hk : 3 ≤ k) : ∀ q, q < k → run k q (off k) = q ∧ cost k q (off k) = k-1 := by
  intro q lt
  have := scroll hk lt (n := k) (by omega)
  omega

theorem fill_iff (hk : 3 ≤ k) :
    Fill k n h ↔ ∃ a b, n = k*a+(k+1)*b ∧ h = (k-1)*a+k*b := by
  constructor
  · rintro ⟨w,rfl,done⟩
    have ok : Returns k w := ⟨fun q lt => (done q lt).1.symm ▸ lt,
      fun i j x y eq => by rwa [(done i x).1,(done j y).1] at eq⟩
    obtain ⟨a,len,c⟩ := prices hk ok (fun i x => (done i x).2)
    exact ⟨a,_,len,c⟩
  rintro ⟨a,b,rfl,rfl⟩
  have low : Fill k k (k-1) := ⟨off k,by simp [off],rotation hk⟩
  have high : Fill k (k+1) k := ⟨on (k+1),by simp [on],fun _ lt => pass_lap hk (Nat.le_of_lt lt)⟩
  exact (low.repeat a).seq (high.repeat b)

end Pinwheel.Collective.Retry
