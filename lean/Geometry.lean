import Variations
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Hann.Spectrum

variable {a b c m e : R}

def Change (a b c m e : R) :=
  (∃ x y, PairMove a b c m e x y) ∨ (∃ x y z, TripleMove a b c m e x y z)

theorem onlyStar (h : Sorted a b c m) (p : 0<e) :
    ¬Change a b c m e ↔ Star a b c m := by
  constructor
  · intro no
    have t : moment a b c m=four*four := by
      apply Classical.byContradiction
      intro n
      exact no (.inl (pair h (lt_of_le_of_ne h.bound n) p))
    by_cases w : c≤a
    · exact h.rigid t w
    exact False.elim (no (.inr (triple h (not_le.mp w) p)))
  rintro ⟨_,_,_,k⟩ (⟨x,y,mv⟩|⟨x,y,z,mv⟩)
  · exact mv.order.2.2 (tr mv.feasible.cap (eqle k.symm))
  exact mv.order.2.2.2 (tr mv.feasible.cap (eqle k.symm))

theorem gainOrder (h : Sorted a b c m) {x y z u v w : R} (s : TripleMove a b c m e x y z)
    (t : TripleMove a b c m e u v w) (g : z<w) : x*y*z<u*v*w := by
  have Y := lt_trans s.order.2.2.1 (lt_of_le_of_lt h.cm (lt_trans s.order.2.2.2 g))
  have X := lt_trans s.order.2.1 Y
  have eq : cubic x y z w = u*v*w-x*y*z := by
    rw [s.roots]
    exact lc (t.roots w) (-1) (by unfold cubic; cring)
  exact lt_of (mul_pos (mul_pos (sub_pos X) (sub_pos Y)) (sub_pos g)) eq.symm

-- The three branches all occur on real spectra with trace four.
def low := two*inv three
def flat := four*inv three

theorem spike : Sorted low low low two ∧ ∀ e, 0<e → ¬Change low low low two e := by
  have z : three*low=two := lc (invE threeP) two (by unfold low; cring)
  have g := nn (mul_pos twoP (inv_pos threeP))
  have r : low≤two := by
    rw [← z]
    exact le_of (mn (nn twoP) g) (by unfold low three; cring)
  have h : Sorted low low low two := by
    refine ⟨⟨g,g,g,nn twoP,?_,?_⟩,refl _,refl _,r⟩
    · unfold mass four; exact lc z 1 (by unfold three two; cring)
    apply eqle
    unfold moment four
    exact lc z (three*low+two) (by unfold three two; cring)
  exact ⟨h,fun _ p => (onlyStar h p).mpr ⟨rfl,rfl,z,rfl⟩⟩

theorem equalExample : Sorted 1 1 1 1 ∧
    ∀ e, 0<e → ∃ x y, PairMove 1 1 1 1 e x y := by
  have g : moment 1 1 1 1 < four*four :=
    lt_of fourP (by unfold moment three four two; cring)
  have h : Sorted 1 1 1 1 := ⟨⟨zero_le_one,zero_le_one,zero_le_one,zero_le_one,
    by unfold mass four two; cring,nn g⟩,refl _,refl _,refl _⟩
  exact ⟨h,fun _ => pair h g⟩

theorem singularExample : Sorted 0 flat flat flat ∧
    moment 0 flat flat flat=four*four ∧
    ∀ e, 0<e → ∃ x y z, TripleMove 0 flat flat flat e x y z := by
  have w : three*flat=four := lc (invE threeP) four (by unfold flat; cring)
  have z : 0<flat := mul_pos fourP (inv_pos threeP)
  have h : moment 0 flat flat flat=four*four := by
    unfold moment; exact lc w (three*flat+four) (by unfold three two; cring)
  have s : Sorted 0 flat flat flat := ⟨⟨refl _,nn z,nn z,nn z,
    lc w 1 (by unfold mass three two; cring),eqle h⟩,nn z,refl _,refl _⟩
  exact ⟨s,h,fun _ => triple s z⟩

#print axioms onlyStar
#print axioms gainOrder
#print axioms spike
#print axioms equalExample
#print axioms singularExample
end Hann.Spectrum
