import Pinwheel.Collective.HandoffJump

/-! Each row is written once per hop, without knowing whether its address is active. -/
namespace Pinwheel.Collective.Handoff

open Inhibit Banks

variable {κ ι σ : Type} {g : Group ι} {wire : κ → κ} {s : Config κ ι}
  {src : κ → Bool} {k : κ} {i x y : ι} {z : σ} {zs : List σ} {goal : κ → ι}
  {p : Plan κ ι σ} {last : Bool}
  {C : Code ι σ} {addr : κ → ι} {f : κ → ι → ι}
  {fs : List (κ → ι → ι)}

def chain (C : Code ι σ) (zs : List σ) (src : κ → Bool) :
    List (κ → ι → ι) → List (Wave κ ι)
  | [] => []
  | f::fs => (jump C src f).issue zs ++ chain C zs (flip src) fs

def encode (C : Code ι σ) (zs : List σ) (src : κ → Bool) (addr : κ → ι) (k : κ) :=
  zs.map (fun z => src k && C (addr k) z)

def expected (C : Code ι σ) (zs : List σ) (wire : κ → κ) (src : κ → Bool)
    (addr : κ → ι) : List (κ → ι → ι) → κ → List Bool
  | [], _ => []
  | f::fs, k =>
    let to := toRow f addr
    encode C zs src to k ++ expected C zs wire (flip src) (to ∘ wire) fs k

def load (C : Code ι σ) (zs : List σ) (src : κ → Bool) (addr : κ → ι)
    (fs : List (κ → ι → ι)) :=
  (init C src addr).issue zs ++ chain C zs (flip src) fs

def trace (C : Code ι σ) (zs : List σ) (wire : κ → κ) (src : κ → Bool)
    (addr : κ → ι) (fs : List (κ → ι → ι)) (k : κ) :=
  encode C zs src addr k ++ expected C zs wire (flip src) (addr ∘ wire) fs k

def validTables (g : Group ι) (fs : List (κ → ι → ι)) := ∀ f ∈ fs, legal g f

theorem chain_length (C : Code ι σ) (zs : List σ) (src : κ → Bool) (fs : List (κ → ι → ι)) :
    (chain C zs src fs).length = zs.length * fs.length := by
  induction fs generalizing src
  · simp [chain]
  · rename_i f fs ih
    simp [chain,ih,length,Nat.mul_succ,Nat.add_comm zs.length]

theorem load_length (C : Code ι σ) (zs : List σ) (src : κ → Bool) (addr : κ → ι)
    (fs : List (κ → ι → ι)) :
    (load C zs src addr fs).length = zs.length*(fs.length+1) := by
  simp [load,chain_length,length,Nat.mul_succ,Nat.add_comm zs.length]

theorem Token.follow (token : Token src g s addr) (sides : opposite wire src)
    (code : Distinct C g zs) (ne : zs ≠ [])
    (inputs : validTables g fs) (k : κ) :
    (compute wire g s (chain C zs src fs)).bits k = expected C zs wire src addr fs k := by
  induction fs generalizing src s addr
  · rfl
  rename_i f fs ih
  have a := token.step sides (inputs f (by simp)) C
  have m := (a.block ne k).1
  have next := a.handoff code ne
  have q := ih next (alternate sides) (fun e h => inputs e (List.mem_cons_of_mem _ h))
  rw [chain,paste,expected]
  exact congr (congrArg List.append m) q

theorem cold (sides : opposite wire src) (hx : ∀ k, addr k ∈ g)
    (code : Distinct C g zs) (ne : zs ≠ [])
    (inputs : validTables g fs) (k : κ) :
    (compute wire g allLive (load C zs src addr fs)).bits k =
       trace C zs wire src addr fs k := by
  have a := boot sides hx C
  have start := a.handoff code ne
  rw [load,paste,trace]
  exact congr (congrArg List.append (a.block ne k).1)
    (start.follow (alternate sides) code ne inputs k)

theorem physical {a t : Nat} {b : Ports a κ ι}
    (sides : opposite wire src) (hx : ∀ k, addr k ∈ g)
    (code : Distinct C g zs) (ne : zs ≠ [])
    (inputs : validTables g fs)
    (sr : ∀ k, ∀ i ∈ g, Prepared ((b k).r i) relay t (zs.length*(fs.length+1)))
    (sd : ∀ k, ∀ i ∈ g, Prepared ((b k).d i) detector t (zs.length*(fs.length+1)))
    (linked : net b wire g t (load C zs src addr fs ++ [blank]))
    (clear : ∀ k, Clear (b k) g (t+12*(zs.length*(fs.length+1)+1)) (zs.length*(fs.length+1)))
    (k : κ) :
    observed (b k) g t (zs.length*(fs.length+1)+1) =
      trace C zs wire src addr fs k ++ [false] := by
  have pr := Banks.program (by rw [load_length]; exact sr) (by rw [load_length]; exact sd)
    linked (by rw [load_length]; exact clear)
  have out := (pr.2 k).1
  rwa [load_length,cold sides hx code ne inputs] at out

end Pinwheel.Collective.Handoff
