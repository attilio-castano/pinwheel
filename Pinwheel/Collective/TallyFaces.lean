import Pinwheel.Collective.TallyDisjoint

/-! A triangle of three prices either has a shorter edge or contains all three corners. -/
namespace Pinwheel.Collective.Tally

open Histogram

variable {x y u v w : Four} {a b c d e f i j k l m n p q r s g : Int}

def Ends (n a b : Int) := (a = 0 ∨ a = n) ∧ (b = 0 ∨ b = n)

theorem extreme (u : Point n a b) (v : Point n c d) (w : Point n e f)
    (l : ¬ Far (n-1) (a-c) (b-d)) (m : ¬ Far (n-1) (c-e) (d-f))
    (r : ¬ Far (n-1) (e-a) (f-b)) : Ends n a b := by
  unfold Far small at l m r
  unfold Point at *
  unfold Ends
  omega

theorem Ends.div (u : Ends n a b) : n ∣ a ∧ n ∣ b := by
  rcases u with ⟨u|u,v|v⟩ <;> simp [u,v]

theorem Ends.area (u : Ends n a d) (v : Ends n b e) (c f : Int) :
    n ∣ Histogram.area a b c d e f := by
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left u.div.1)
    (Int.dvd_mul_of_dvd_left v.div.1)) (Int.dvd_mul_of_dvd_right (Int.dvd_sub u.div.2 v.div.2))

theorem narrow (w : Point n e f) (v : Point n c d) (l : Far (n-1) (a-c) (b-d)) :
    small ((n-1)*n) (area a c e b d f) := by
  have eq : (a-c)*(f-d)-(e-c)*(b-d) = -area a c e b d f := by unfold area; grind
  rw [← smallNeg,← eq]
  exact l.bound w v

theorem face (u : Point n a b) (v : Point n c d) (w : Point n e f)
    (bad : Ends n a b → Ends n c d → Ends n e f → False) :
    small ((n-1)*n) (area a c e b d f) := by
  by_cases l : Far (n-1) (a-c) (b-d)
  · exact narrow w v l
  by_cases m : Far (n-1) (c-e) (d-f)
  · rw [show area a c e b d f = area c e a d f b by unfold area; grind]
    exact narrow u w m
  by_cases r : Far (n-1) (e-a) (f-b)
  · rw [show area a c e b d f = area e a c f b d by unfold area; grind]
    exact narrow v u r
  exact False.elim (bad (extreme u v w l m r) (extreme v w u m r l) (extreme w u v r l m))

theorem Full.four (r : Full n x y) (size : 2 ≤ n)
    (b : Ends n x.b y.b) (a : Ends n x.a y.a) (z : Ends n x.z y.z) : False := by
  have rot (a b c d e f : Int) : area a b c d e f = area b c a e f d := by unfold area; grind
  apply r.primitive n size
  refine ⟨b.area a _ _,?_,?_,a.area b _ _⟩
  · simp only [minor]
    rw [rot,rot]
    exact z.area a _ _
  simp only [minor]
  rw [rot]
  exact b.area z _ _

theorem Full.faces (r : Full n x y) (size : 2 ≤ n) :
    small ((n-1)*n) (minor x y).h ∧ small ((n-1)*n) (minor x y).b ∧
    small ((n-1)*n) (minor x y).a ∧ small ((n-1)*n) (minor x y).z := by
  obtain ⟨h,b,a,z⟩ := r.region
  exact ⟨face b a z (r.four size),face a h z (fun ma mh => r.front.four size mh ma),
    face h b z (fun mh mb => r.outside.four size mb mh),
    face a b h (fun ma mb mh => r.back.outside.four size mb mh ma)⟩

end Pinwheel.Collective.Tally
