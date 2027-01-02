import Pinwheel.Collective.SubscriptionOwners

/-! Use the two checks 0111 and 1012 modulo three. Shift the symbols
up by one to leave zero free for a wait. Insert the wait in each of
the five positions. -/
namespace Pinwheel.Collective.Subscription

open Stars

variable {u r k t d a b c n m : Nat} {w : List Nat}
  {x y z : Name} {l : Family} {f g : Name → Bool}
  {rs : List (Row n)} {o : Row n} {v i j : Fin n}
  {mask : Option (List Bool)} {bs : List Bool} {home backup showAt : Fin n → Name} {onAir : Fin n → Bool} {holes : Family}

def place (c d a b : Nat) : Family :=
  [[0,c,d,a,b],[c,0,d,a,b],[c,d,0,a,b],[c,d,a,0,b],[c,d,a,b,0]]

def word (a b : Nat) :=
  place ((9-(a+2*b))%3 + 1) ((9-(a+b))%3 + 1) (a+1) (b+1)

def centers := (List.range 3).flatMap (fun a => (List.range 3).flatMap (word a))

def reservedNames (g : Nat) := centers.take g

theorem forty_five : centers.length = 45 := by
  decide +kernel

theorem shape : centers ⊆ layer (grid 3 5) 4 := by
  decide +kernel

theorem separated : centers.Pairwise apart := by
  unfold apart
  decide +kernel

end Pinwheel.Collective.Subscription
