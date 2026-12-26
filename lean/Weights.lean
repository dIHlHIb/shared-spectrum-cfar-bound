-- Copyright (c) 2026 dIHlHIb. MIT.
import Lagrange

namespace Hann.Poly

-- Produce the common denominator rather than assuming the
-- divided-difference equations have a solution in integers.
def productSq (f : Int → Int) : List Int → Int
  | [] => 1
  | x::xs => f x * f x * productSq f xs

theorem positiveProduct (f : Int → Int) (l : List Int) (h : ∀ x ∈ l, f x ≠ 0) :
    0 < productSq f l := by
  induction l with
  | nil => exact Int.zero_lt_one
  | cons x xs ih =>
    have u := h x (by simp)
    have sq : 0 < f x * f x := by
      by_cases p : 0 < f x
      · exact Int.mul_pos p p
      have n : 0 < -f x := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_pos n n
    exact Int.mul_pos sq (ih fun y hy => h _ (by simp [hy]))

theorem extract (f : Int → Int) (l : List Int) (x : Int) (h : x ∈ l) :
    productSq f l = f x*f x*productSq f (l.erase x) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases eq : a=x
    · subst a; simp [productSq]
    rw [productSq,ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq)),
      List.erase_cons_tail (by simp [eq]),productSq,Int.mul_left_comm]

def divisor (d : Poly) (l : List Int) (x : Int) := eval d x * slope l x
def scaleFor (d : Poly) (l : List Int) := productSq (divisor d l) l
def weights (d n : Poly) (l : List Int) (x : Int) :=
  eval n x * divisor d l x * productSq (divisor d l) (l.erase x)

theorem distinctFormula (l : List Int) (h : l.Nodup) (ne : l ≠ [])
    (d n : Poly) (pos : ∀ x ∈ l, 0 < eval d x) :
    let w := weights d n l
    let s := scaleFor d l
    0 < s ∧
    (∀ x ∈ l, w x * (eval d x * slope l x) = eval n x * s) ∧
    coeff (l.length-1) (blend w l) = (l.map w).sum ∧
    (∀ j, l.length ≤ j → coeff j (blend w l) = 0) ∧
    ∃ q, ∀ x, eval d x * eval (blend w l) x - eval n x * s =
      eval (vanish l) x * eval q x := by
  have hs : 0 < scaleFor d l :=
    positiveProduct _ _ (fun x hx => Int.mul_ne_zero (Int.ne_of_gt (pos x hx)) (nonzeroSlope l h x))
  have eq (x : Int) (hx : x ∈ l) :
      weights d n l x * (eval d x * slope l x) = eval n x * scaleFor d l := by
    rw [weights,scaleFor,extract _ l x hx]
    unfold divisor
    ac_rfl
  have out := distinctInterpolation l h ne d n (weights d n l) _ hs pos
    (by intro a ha; rw [Int.mul_left_comm]; exact eq _ ha)
  exact ⟨hs,eq,out.2.2⟩

theorem exampleNodes :
    let l : List Int := [1,3]
    let w := weights (C 1) X l
    scaleFor (C 1) l = 16 ∧ w 1 = -8 ∧ w 3 = 24 ∧ coeff 1 (blend w l) = 16 := by
  decide

example := distinctFormula [1,3] (by decide) (by decide) (C 1) X
  (by intro x _; exact Int.zero_lt_one)

#print axioms positiveProduct
#print axioms extract
#print axioms distinctFormula
#print axioms exampleNodes
end Hann.Poly
