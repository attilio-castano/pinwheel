import Pinwheel.Collective.RadixBalance

/-! Arbitrarily many independent columns of arbitrary lengths, with one blank each. -/
namespace Pinwheel.Collective.Radix

open Inhibit

variable {ι : Type} {g : Group ι} {s : States ι} {i : ι} {o : ι → Bool}
  {xs ys : List (ι → Bool)} {k n x y t : Nat}
  {a b : Bool} {u v : List Bool}

abbrev Contest (ι : Type) := List (ι → Bool)
abbrev Season (ι : Type) := List (Contest ι)

variable {ws : Season ι}

def slots : Season ι → List (Command ι)
  | [] => []
  | xs::ws => xs.map offer ++ reset :: slots ws

def answersOf (g : Group ι) : Season ι → List Bool
  | [] => []
  | xs::ws => (run g initial xs).words ++ false :: answersOf g ws

def data : Season ι → Nat
  | [] => 0
  | xs::ws => xs.length + data ws

def losses (g : Group ι) (i : ι) : Season ι → Nat
  | [] => 0
  | xs::ws => (if score xs i = best g initial xs then 0 else 1) + losses g i ws

def charge (g : Group ι) (i : ι) : Season ι → Nat
  | [] => 0
  | xs::ws => bits (score xs i ^^^ best g initial xs) + charge g i ws

def replay (g : Group ι) (ws : Season ι) := play g initial (slots ws)

theorem series (g : Group ι) (xs : Contest ι) (ws : Season ι) :
    replay g (xs::ws) = chain (run g initial xs)
      { replay g ws with words := false :: (replay g ws).words } := by
  unfold replay run
  rw [slots,concat]
  simp only [play,(quiet g _ reset rfl).1,(quiet g _ reset rfl).2.1]
  unfold creditR creditD listens
  simp only [(quiet g _ reset rfl).1]
  simp [initial,muted,reset]

theorem record (g : Group ι) (ws : Season ι) :
    (replay g ws).words = answersOf g ws := by
  induction ws
  · rfl
  · simp [series,chain,answersOf, *]

theorem sizes (ws : Season ι) : (slots ws).length = data ws + ws.length := by
  induction ws
  · rfl
  · simp [slots,data, *]; omega

theorem credits (ws : Season ι) : active (slots ws) = data ws := by
  induction ws
  · rfl
  · rename_i xs ws ih
    have e : active (xs.map offer) = xs.length := by
      simp [active,List.countP_map,Function.comp_def,offer]
    unfold active at *
    simp [slots,List.countP_append,e,ih,data,reset]

theorem blank (hne : ws ≠ []) : ∃ w, slots ws = w ++ [reset] := by
  induction ws
  · contradiction
  rename_i xs ws ih
  by_cases e : ws = []
  · exact ⟨xs.map offer,by rw [e,slots,slots]⟩
  obtain ⟨w,p⟩ := ih e
  exact ⟨xs.map offer ++ reset::w, by simp [slots,p]⟩

theorem bill (ws : Season ι) (hi : i ∈ g) :
    (replay g ws).detectorHits i = charge g i ws ∧
    (replay g ws).relayHits i + charge g i ws = data ws + losses g i ws := by
  induction ws
  · exact ⟨rfl,rfl⟩
  rename_i xs ws ih
  have h : Active g initial := ⟨i,hi,rfl⟩
  have e := lost_price (xs:=xs) h hi rfl
  have p := xor_time (xs:=xs) h hi rfl
  rw [series]
  simp only [chain,plus,charge,data,losses]
  exact ⟨by rw [p,ih.1], by omega⟩

end Pinwheel.Collective.Radix
