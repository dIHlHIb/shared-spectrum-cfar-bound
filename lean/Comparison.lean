-- Copyright (c) 2026 dIHlHIb. MIT.
import Std

namespace Comparison

-- Section 2. Includes the gap across the wrap at the minimum DFT size.
theorem guard (n i j : Nat) (hn : 39 ≤ n)
    (hi : 3 ≤ i ∧ i ≤ 18) (hj : 3 ≤ j ∧ j ≤ 18) :
    3 ≤ min i (n-i) ∧ 3 ≤ min (i+j) (n-(i+j)) := by omega

def J (i j : Nat) : Int :=
  match (i-j)+(j-i) with
  | 0 => 6
  | 1 => -4
  | 2 => 1
  | _ => 0

def traceSum (f : Nat → Int) := ((List.range 16).map f).sum
def tr2 := traceSum fun i => traceSum fun j => J i j * J j i
def tr3 := traceSum fun i => traceSum fun j => traceSum fun k => J i j * J j k * J k i

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem moments :
    4608 * (2 * tr2) = 271 * 192^2 ∧
    147456 * (2 * tr3) = 581 * 192^3 := by decide +kernel

/- Section 4. Taylor coefficients at p/q multiplied by q^(degree-index).
The r-dependent correction d is in fifteenths. -/
def positive12 (r p q : Int) : Prop :=
  0 < q ∧ 0 < p-r*q ∧
  0 < p*p-2*r*p*q+r*(r-1)*q*q ∧ 0 < 2*p-2*r*q

def nonnegative3 (r d p q : Int) : Prop :=
  let a := -15*r*(r-1)*(r-2)
  let b := (45-d)*r*(r-1)
  let c := (2*d-45)*r
  let e := 15-d
  0 < q ∧ 0 ≤ a*q^3+b*p*q^2+c*p^2*q+e*p^3 ∧
    0 ≤ b*q^2+2*c*p*q+3*e*p^2 ∧ 0 ≤ c*q+3*e*p ∧ 0 ≤ e

-- L is in hundredths and the rate u is i/j.
def etaNum (L i : Int) := 4*L*i*3*4608
def etaDen (L i j : Int) := 100*j*3*4608+4*L*i*271

abbrev tests (L r d : Int) :=
  positive12 r (etaNum L 1) (etaDen L 1 2) ∧
  nonnegative3 r d (etaNum L 1) (etaDen L 1 2)

abbrev tableRow (L d₁ d₂ d₃ : Int) :=
  tests L 3 0 ∧ tests L 4 d₁ ∧ tests L 5 d₂ ∧ tests L 6 d₃ ∧
  nonnegative3 6 0 (etaNum L 2) (etaDen L 2 3)

theorem shifts :
    tableRow 575 5 0 (-15) ∧ tableRow 864 9 5 0 := by
  dsimp only [tableRow, tests, positive12, nonnegative3]
  repeat' apply And.intro
  all_goals decide +kernel

-- Section 5. Q with the upper gain H in hundredths.
def qNum (H d₁ d₂ d₃ : Int) :=
  H^3 * 581 * (15-d₁) * (45-d₂) * (45-2*d₃)
def qDen : Int := 100^3 * 147456 * 15 * 45 * 45

theorem factors :
    6250*qNum 576 5 0 (-15) = 5229*qDen ∧
    3317760000*qNum 865 9 5 0 = 3008253577*qDen ∧
    qNum 576 5 0 (-15) < qDen ∧ qNum 865 9 5 0 < qDen := by decide +kernel

-- Common-denominator D values. E is the opposing term in (1).
-- H^3 bounds t^3 in hundredths cubed throughout each interval.
theorem dominates (D₀ D₁ D₂ D₃ E : Int) (h : 0 < D₃)
    (bounds :
      (15*D₀ ≤ 10*D₁ ∧ 45*D₁ ≤ 45*D₂ ∧ 45*D₂ ≤ 75*D₃ ∧
       100^3*147456*E ≤ 576^3*581*D₀) ∨
      (15*D₀ ≤ 6*D₁ ∧ 45*D₁ ≤ 40*D₂ ∧ 45*D₂ ≤ 45*D₃ ∧
       100^3*147456*E ≤ 865^3*581*D₀)) :
    0 < D₃ - E := by
  have a : (100:Int)^3*147456 = 147456000000 := by decide
  have b : (576:Int)^3*581 = 111030829056 := by decide
  have c : (865:Int)^3*581 = 376031697125 := by decide
  rw [a,b,c] at bounds
  omega

#print axioms guard
#print axioms moments
#print axioms shifts
#print axioms factors
#print axioms dominates
end Comparison
namespace Comparison

private theorem sq (x : Int) : 0 ≤ x*x := by
  if h : 0 ≤ x then exact Int.mul_nonneg h h
  else
    have k : 0 ≤ -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg k k

private theorem equalOfSq (x y : Int) (h : (x-y)*(x-y) ≤ 0) : x = y := by
  have k := sq (x-y)
  have t : (x-y)*(x-y) = 0 := by omega
  have := Int.mul_eq_zero.mp t
  omega

-- Arbitrary common units, no ordering required. This also covers zero modes.
theorem cap (m a b c : Int) (hm : 0 ≤ m) (ht : 0 < m+a+b+c)
    (feasible : 3*(m*m+a*a+b*b+c*c) ≤ (m+a+b+c)*(m+a+b+c)) :
    2*m ≤ m+a+b+c ∧ (m = 0 ∨ 2*m = m+a+b+c → a=b ∧ b=c) := by
  have h₁ := sq (a-b)
  have h₂ := sq (b-c)
  have h₃ := sq (a-c)
  have e : (a-b)*(a-b)+(b-c)*(b-c)+(a-c)*(a-c)+2*(m*(m-(a+b+c))) ≤ 0 := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.mul_comm, Int.add_comm] at feasible ⊢
    omega
  constructor
  · apply Decidable.byContradiction
    intro h
    have k := Int.mul_pos (show 0 < m by omega) (show 0 < m-(a+b+c) by omega)
    omega
  · intro he
    have h : m*(m-(a+b+c)) = 0 := by
      apply Int.mul_eq_zero.mpr
      omega
    exact ⟨equalOfSq a b (by omega),equalOfSq b c (by omega)⟩

-- Last step of the maximization, once the smaller three agree.
theorem saturation (m a : Int) (hm : 0 < m)
    (h : 3*(m*m+a*a+a*a+a*a) = (m+a+a+a)*(m+a+a+a)) :
    m = 3*a := by
  have e : m*(m-(a+a+a)) = 0 := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_comm,
      Int.add_comm] at h ⊢
    omega
  have := Int.mul_eq_zero.mp e
  omega
#print axioms cap
#print axioms saturation
end Comparison

namespace Comparison

-- Common scale 2/3. Equality in the moment bound with a strict top mode.
theorem spike :
    0 < (3:Int) ∧ 0 < (3:Int)+1+1+1 ∧
    3*((3:Int)*3+1*1+1*1+1*1) = (3+1+1+1)*(3+1+1+1) ∧
    2*(3:Int) = 3+1+1+1 ∧ 1 < (3:Int) := by decide

-- Nonzero opposing terms, with equality in all three D comparisons.
example : 0 < (9:Int) - 7 :=
  dominates 10 15 15 9 7 (by decide) (by decide)
example : 0 < (45:Int) - 40 :=
  dominates 16 40 45 45 40 (by decide) (by decide)
example : 3 ≤ min 18 (39-18) ∧ 3 ≤ min (18+18) (39-(18+18)) :=
  guard 39 18 18 (by decide) (by decide) (by decide)
#print axioms spike
end Comparison
