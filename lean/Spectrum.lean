import GridBase
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Hann.Spectrum


-- Normalization is trace four, as in Sections 1 through 5.
abbrev two : R := 1+1
abbrev three : R := two+1
abbrev four : R := two+two
def mass (a b c m : R) := a+b+c+m
def moment (a b c m : R) := three*(a*a+b*b+c*c+m*m)
structure Box (a b c m : R) : Prop where
  nn : 0≤a
  nb : 0≤b
  nc : 0≤c
  nm : 0≤m
  trace : mass a b c m=four
  bound : moment a b c m≤four*four
structure Sorted (a b c m : R) : Prop extends Box a b c m where
  ab : a≤b
  bc : b≤c
  cm : c≤m

def Star (a b c m : R) := a=b ∧ b=c ∧ three*a=two ∧ m=two

theorem twoP : 0<two := add_pos zero_lt_one zero_le_one
theorem threeP : 0<three := add_pos twoP zero_le_one
theorem fourP : 0<four := add_pos twoP (nn twoP)

variable {a b c m u v w : R}
theorem subZero (h : a-b=0) : a=b := lc h 1 (by cring)

theorem eqSquares (h : (a-b)*(a-b)≤0) : a=b := by
  by_cases e : a-b=0
  · exact subZero e
  exact False.elim (Fld.mul_ne e e (le_antisymm _ _ h (mul_self_nonneg _)))

theorem Box.energy (h : Box a b c m) :
    (a-b)*(a-b)+(b-c)*(b-c)+(a-c)*(a-c)+four*m*(m-two) ≤ 0 := by
  have e := h.trace
  unfold mass four two at e
  refine lin h.bound ?_
  unfold moment three four two
  exact lc e (a+b+c-m+(1+1+(1+1))) (by cring)

theorem Box.cap (h : Box a b c m) : m≤two := by
  apply Classical.byContradiction
  intro n
  have z := mul_pos (mul_pos fourP (lt_trans twoP (not_le.mp n))) (sub_pos (not_le.mp n))
  apply z
  exact tr (plusL _ (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (mul_self_nonneg _))) h.energy

theorem Box.faces (h : Box a b c m) (e : m=0 ∨ m=two) :
    a=b ∧ b=c ∧ moment a b c m=four*four := by
  have v := h.energy
  have w : four*m*(m-two)=0 := by rcases e with e|e <;> rw [e] <;> cring
  rw [w,add_zero] at v
  have z := tr (plusR _ (mul_self_nonneg _)) v
  have l := eqSquares (tr (plusR _ (mul_self_nonneg _)) z)
  have r := eqSquares (tr (plusL _ (mul_self_nonneg _)) z)
  refine ⟨l,r,?_⟩
  subst a; subst b
  have t := h.trace
  unfold mass four two at t
  unfold moment three four two
  exact lc t (c+c+c-m+(1+1+(1+1))) (by
    unfold four two at w
    exact lc w 1 (by cring))

theorem Sorted.maxPos (h : Sorted a b c m) : 0<m := by
  by_cases e : m=0
  · have k := h.trace
    have z := add_le_add (add_le_add (add_le_add (tr h.ab (tr h.bc h.cm))
      (tr h.bc h.cm)) h.cm) (refl m)
    change mass a b c m≤_ at z
    rw [k,e,add_zero,add_zero,add_zero] at z
    exact absurd z fourP
  exact lt_of_le_of_ne h.nm (Ne.symm e)

theorem Sorted.atTop (h : Sorted a b c m) (v : m=two) : Star a b c m := by
  obtain ⟨l,r,_⟩ := h.faces (.inr v)
  refine ⟨l,r,?_,v⟩
  have k := h.trace
  rw [← r,← l,v] at k
  unfold mass four two at k
  unfold three two; exact lc k 1 (by cring)

theorem Sorted.rigid (h : Sorted a b c m) (tight : moment a b c m=four*four)
    (e : c≤a) : Star a b c m := by
  have l := le_antisymm _ _ h.ab (tr h.bc e)
  have r := le_antisymm _ _ h.bc (tr e h.ab)
  apply h.atTop
  have k := h.trace
  subst a; subst b
  have z : four*m*(m-two)=0 := by
    unfold mass four two at k
    unfold moment three four two at tight
    unfold four two
    exact lc tight 1 (lc k (-(c+c+c-m+(1+1+(1+1)))) (by cring))
  apply subZero
  apply Fld.cancel (ne_of_gt (mul_pos fourP h.maxPos))
  rw [z,mul_zero]

#print axioms Box.cap
#print axioms Box.faces
#print axioms Sorted.rigid
end Hann.Spectrum
