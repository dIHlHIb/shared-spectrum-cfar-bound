-- Copyright (c) 2026 dIHlHIb. MIT.
import Degree
import Weights

namespace Hann.Poly

-- Homogeneous Laplace factors. At t=1 these are 1+s v.
def factors (s t : Int) : List Int → Int
  | [] => 1
  | a::l => (t+s*a)*factors s t l

-- Numerator of the sum of simple fractions w_i/(t+s v_i)
-- after clearing the product of all linear denominators.
def cleared (w : Int → Int) (s t : Int) : List Int → Int
  | [] => 0
  | a::l => w a * factors s t l + (t+s*a)*cleared w s t l

theorem factorDegree (l : List Int) (s : Int) :
    Below (l.length+1) (fun t => factors s t l) := by
  induction l with
  | nil => exact Below.constant 1
  | cons a l ih => exact Below.linear (s*a) ih

theorem clearedDegree (l : List Int) (s : Int) (w : Int → Int) :
    Below l.length (fun t => cleared w s t l) := by
  induction l with
  | nil => exact Below.zero 0
  | cons a l ih =>
    exact Below.plus (Below.scale (w a) (factorDegree l s)) (Below.linear (s*a) ih)

private theorem evaluateFactors (l : List Int) (s a : Int) :
    factors s (-s*a) l = (-s)^l.length * eval (vanish l) a := by
  induction l with
  | nil => simp [factors,vanish,eval]
  | cons b l ih =>
    rw [factors,ih,List.length_cons,Int.pow_succ,vanish,evalFactor,
      show -s*a+s*b=(-s)*(a-b) by rw [Int.mul_sub,Int.neg_mul s b]; omega]
    ac_rfl

private theorem cancelPole (l : List Int) (s a : Int) (h : a ∈ l) (w : Int → Int) :
    cleared w s (-s*a) l = w a * factors s (-s*a) (l.erase a) := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases eq : b=a
    · subst b
      rw [cleared,List.erase_cons_head,Int.neg_mul,Int.add_left_neg,Int.zero_mul,Int.add_zero]
    have mem := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
    have v : factors s (-s*a) l = 0 := by rw [evaluateFactors,roots mem,Int.mul_zero]
    rw [cleared,v,ih mem,List.erase_cons_tail (by simp [eq]),factors,Int.mul_zero,
      Int.zero_add,Int.mul_left_comm]

-- For distinct scales the simple-fraction coefficients solve
-- w_i P'(v_i) = scale v_i^(k-1). This is an identity of products,
-- valid even when one of the individual linear factors vanishes.
theorem fractions (l : List Int) (nd : l.Nodup) (ne : l ≠ [])
    (scale : Int) (w : Int → Int)
    (res : ∀ a ∈ l, w a * slope l a = scale*a^(l.length-1))
    (s : Int) (nz : s ≠ 0) (t : Int) :
    cleared w s t l = scale*t^(l.length-1) := by
  have deg : Below l.length (fun x => scale*x^(l.length-1)) := by
    have h := Below.scale scale (Below.power (l.length-1))
    rwa [show l.length-1+1=l.length by cases l <;> simp_all] at h
  refine Below.unique l nd s nz (clearedDegree l s w) deg ?_ t
  intro a ha
  rw [cancelPole l s a ha,evaluateFactors,List.length_erase_of_mem ha,Int.mul_left_comm (w a)]
  change (-s)^(l.length-1) * (w a*slope l a) = _
  have prod (i : Nat) : (-s*a)^i = (-s)^i * a^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Int.pow_succ,ih,Int.pow_succ,Int.pow_succ]
      ac_rfl
  rw [res a ha,prod]
  ac_rfl

-- Common scale with the interpolation weights for n(X)=X^(k-1)e(X).
-- Multiply each survival coefficient by the corresponding transform
-- e(a)/d(a) before summing. No distribution theory is assumed here.
def survival (d : Poly) (l : List Int) (a : Int) :=
  a^(l.length-1) * eval d a * divisor d l a * productSq (divisor d l) (l.erase a)

theorem averaging (l : List Int) (nd : l.Nodup) (ne : l ≠ [])
    (d e : Poly) (pos : ∀ a ∈ l, 0 < eval d a) :
    let k := l.length
    let n := times (power X (k-1)) e
    let w := weights d n l
    let scale := scaleFor d l
    0 < scale ∧
    (∀ s t : Int, s ≠ 0 → cleared (survival d l) s t l = scale*t^(k-1)) ∧
    (∀ a ∈ l, w a * eval d a = survival d l a * eval e a) ∧
    coeff (k-1) (blend w l) = (l.map w).sum ∧
    (∀ j, k ≤ j → coeff j (blend w l) = 0) ∧
    ∃ q, ∀ x, eval d x * eval (blend w l) x - eval n x * scale =
      eval (vanish l) x * eval q x := by
  let n := times (power X (l.length-1)) e
  have f := distinctFormula l nd ne d n pos
  refine ⟨f.1,?_,?_,f.2.2⟩
  · intro s t nz
    apply fractions l nd ne _ _ _ s nz t
    intro a ha
    rw [survival,scaleFor,extract _ l a ha]
    unfold divisor
    ac_rfl
  · intro a _
    rw [weights,survival,eval,evalPower,eval]
    ac_rfl

example := averaging [1,3] (by decide) (by decide) (C 1) (C 1)
  (by intro a _; exact Int.zero_lt_one)

#print axioms factorDegree
#print axioms clearedDegree
#print axioms fractions
#print axioms averaging
end Hann.Poly
