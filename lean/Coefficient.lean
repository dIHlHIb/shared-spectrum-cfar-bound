-- Copyright (c) 2026 dIHlHIb. MIT.
import Interpolation
import Weights

namespace Hann.Poly

-- Translation of the cubic does not alter its leading coefficient.
theorem coefficient (r : Cubic) : coeff 3 (representative r) = r.lead := by
  simp only [representative,coeff,quotient,linear,eval,Int.zero_mul,Int.add_zero,
    Int.one_mul,Int.zero_add,Int.mul_zero]

-- Strict signs with respect to the X^3 coefficient itself.
def Test (p k : Nat) (fail : Bool) :=
  (∃ r, Remainder (D p) N r) ∧
  ∀ r, Remainder (D p) N r →
    if fail then r.den < (k:Int)*coeff 3 (representative r)
    else (k:Int)*coeff 3 (representative r) < r.den

theorem cutoffs :
    Test 575333024 10000 true ∧ Test 575333025 10000 false ∧
    Test 864674471 1000000 true ∧ Test 864674472 1000000 false := by
  simpa only [Test,coefficient,Sign,Side] using signs

-- The cubic safety predicate in the public grid theorem may thus
-- be replaced at every tick by polynomial divisibility.
def Within (p k : Nat) :=
  ∀ r, Remainder (D p) N r → (k:Int)*coeff 3 (representative r) ≤ r.den

theorem gridReduction (p k : Nat) : Within p k ↔ AtLimit p k := by
  simp only [Within,AtLimit,reduction,coefficient]

#print axioms coefficient
#print axioms cutoffs
#print axioms gridReduction
end Hann.Poly
