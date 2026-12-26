-- Copyright (c) 2026 dIHlHIb. MIT.
import Strip

namespace Hann.Poly

-- Numerator of r in the translated basis used in Section 6.
def representative (r : Cubic) : Poly :=
  plus (C r.u) (times (linear 1)
    (plus (C r.v) (times (linear 1) (plus (C r.w) (times (linear 1) (C r.lead))))))

theorem repJet (r : Cubic) :
    jet (representative r) = ⟨r.u,r.v,r.w,atThree r⟩ := by
  have h : jet (linear 1) = ⟨0,1,0,2⟩ := by rfl
  unfold representative
  simp only [jet,h,constJ,add,mul,Int.zero_mul,Int.one_mul,Int.add_zero,Int.zero_add,atThree]
  congr 1
  omega

-- Polynomial congruence with denominators cleared, independent of jets.
def Remainder (d n : Poly) (r : Cubic) : Prop :=
  0 < r.den ∧ ∃ q : Poly, ∀ x,
    eval d x * eval (representative r) x - eval n x * r.den =
      (x-1)^3 * (x-3) * eval q x

theorem matchesIff (d n : Poly) (r : Cubic) :
    Remainder d n r ↔ Matches (jet d) (jet n) r := by
  let f := plus (times d (representative r)) (minus (times n (C r.den)))
  have eq : Remainder d n r ↔ 0 < r.den ∧ Multiple f := by
    simp only [Remainder,Multiple,f,eval,modulus,evalPower,line,Int.sub_eq_add_neg]
  rw [eq,divisible]
  simp only [f,jet,repJet,add,neg,mul,constJ,Int.mul_zero,Int.zero_add,Int.add_zero,Matches,
    Jet.mk.injEq]
  omega

theorem reduction (p : Nat) (r : Cubic) :
    Remainder (D p) N r ↔ Matches (denominator p) numerator r := by
  rw [matchesIff,denominatorJet,numeratorJet]

-- Existence for arbitrary integer polynomial data with positive
-- denominators at both nodes. The common denominator is 8 d(3) d(1)^3.
theorem solveMatches (d n : Jet) (ha : 0 < d.a) (hv : 0 < d.v) :
    Matches d n (solve d n) := by
  have g := Int.mul_pos (show (0:Int) < 8 by decide) hv
  have h := Int.mul_pos g (Int.mul_pos (Int.mul_pos ha ha) ha)
  refine ⟨h,?_,?_,?_,?_⟩
  · dsimp only [solve]
    ac_rfl
  · simp only [solve,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  · simp only [solve,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    omega
  · let a := d.a*d.a*n.a
    let b := d.a*(d.a*n.b - d.b*n.a)
    let c := d.a*d.a*n.c - d.b*(d.a*n.b-d.b*n.a) - d.a*d.c*n.a
    let t := d.a*d.a*d.a
    let z := 8*d.v
    change d.v*(z*a+2*(z*b)+4*(z*c)+8*(n.v*t-d.v*(a+2*b+4*c))) = n.v*(z*t)
    rw [Int.mul_left_comm 2 z,Int.mul_left_comm 4 z,← Int.mul_add z,← Int.mul_add z,
      Int.mul_sub 8,← Int.mul_assoc 8 d.v, show 8*d.v=z by rfl]
    rw [show z*(a+2*b+4*c) + (8*(n.v*t)-z*(a+2*b+4*c)) = 8*(n.v*t) by omega]
    unfold z
    ac_rfl

theorem interpolate (d n : Poly) (ha : 0 < eval d 1) (hv : 0 < eval d 3) :
    (∃ r, Remainder d n r) ∧
    ∀ r s, Remainder d n r → Remainder d n s → r.lead*s.den = s.lead*r.den := by
  rw [← (nodes d).1] at ha
  rw [← (nodes d).2] at hv
  exact ⟨⟨_,(matchesIff _ _ _).mpr (solveMatches _ _ ha hv)⟩,fun r s hr hs =>
    uniqueLead ha hv ((matchesIff _ _ _).mp hr) ((matchesIff _ _ _).mp hs)⟩

-- Independent polynomial statement of the four endpoint tests.
def Sign (p k : Nat) (fail : Bool) : Prop :=
  (∃ r, Remainder (D p) N r) ∧ ∀ r, Remainder (D p) N r → Side k fail r

theorem signIff (p k : Nat) (fail : Bool) : Sign p k fail ↔ Endpoint p k fail := by
  simp only [Sign,Endpoint,reduction]

theorem signs :
    Sign 575333024 10000 true ∧ Sign 575333025 10000 false ∧
    Sign 864674471 1000000 true ∧ Sign 864674472 1000000 false :=
  ⟨(signIff _ _ _).mpr lowFail,(signIff _ _ _).mpr lowSafe,
   (signIff _ _ _).mpr highFail,(signIff _ _ _).mpr highSafe⟩

theorem examplePolynomial : Remainder (C 1) (power X 3) ⟨1,3,3,1,1⟩ := by
  rw [matchesIff]
  decide

#print axioms repJet
#print axioms matchesIff
#print axioms reduction
#print axioms solveMatches
#print axioms interpolate
#print axioms signIff
#print axioms signs
#print axioms examplePolynomial
end Hann.Poly
