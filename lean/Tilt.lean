import Geometry
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Hann.Spectrum

-- The real weighted sum in the tilted mean. The list carries both
-- copies of the strip spectrum, and may contain zero components.
def total : List R → R
  | [] => 0
  | h::hs => h+total hs
def s2 : List R → R
  | [] => 0
  | h::hs => h*h+s2 hs

def term (s a : R) := a*inv (1+s*a)
def group (a b c m s h : R) := term s (a*h)+term s (b*h)+term s (c*h)+term s (m*h)
def weighted (a b c m s : R) : List R → R
  | [] => 0
  | h::hs => group a b c m s h+weighted a b c m s hs
def denom (s : R) (hs : List R) := 1+four*inv three*s*s2 hs
def eta (s : R) (hs : List R) := four*s*inv (denom s hs)

variable {s a b c m h D : R} {hs : List R}
theorem tangent (p : 0≤s) (q : 0≤a) (D : R) :
    (D+D-1)*a ≤ D*D*term s a+s*(a*a) := by
  have z := add_pos zero_lt_one (mn p q)
  apply cut z
  exact le_of (mn q (mul_self_nonneg (D-(1+s*a))))
    (lc (invE z) (D*D*a) (by unfold term; cring))

theorem groupBound (l : Box a b c m) (p : 0≤s) (q : 0≤h) (D : R) :
    (D+D-1)*(four*h) ≤ D*D*group a b c m s h+s*(a*a+b*b+c*c+m*m)*(h*h) := by
  have r := add_le_add (add_le_add (tangent p (mn l.nn q) D) (tangent p (mn l.nb q) D))
    (add_le_add (tangent p (mn l.nc q) D) (tangent p (mn l.nm q) D))
  exact lin r (lc l.trace ((D+D-1)*h) (by unfold mass group; cring))

theorem weightedBound (l : Box a b c m) (p : 0≤s) (q : ∀ x, x∈hs → 0≤x) (D : R) :
    (D+D-1)*(four*total hs) ≤ D*D*weighted a b c m s hs+s*(a*a+b*b+c*c+m*m)*s2 hs := by
  induction hs with
  | nil => exact eqle (by simp only [total,weighted,s2]; cring)
  | cons h hs ih =>
    rw [total,weighted,s2]
    exact lin2 (groupBound l p (q h (by simp)) D) (ih (fun x m => q x (by simp [m]))) (by cring)

theorem s2pos (hs : List R) : 0≤s2 hs := by
  induction hs with
  | nil => exact refl _
  | cons h hs ih => exact add_nonneg (mul_self_nonneg _) ih

theorem denP (p : 0≤s) (hs : List R) : 0<denom s hs :=
  add_pos zero_lt_one (mn (mn (mn (nn fourP) (nz threeP)) p) (s2pos hs))

theorem etaBound (l : Box a b c m) (p : 0≤s) (q : ∀ x, x∈hs → 0≤x) (sum : total hs=1) :
    eta s hs ≤ s*weighted a b c m s hs := by
  let D := denom s hs
  have z := denP p hs
  have t := weightedBound l p q D
  rw [sum,mul_one] at t
  have C : s*(a*a+b*b+c*c+m*m)*s2 hs ≤ four*(D-1) := by
    apply cut threeP
    exact lin (mr (ml p l.bound) (s2pos hs))
      (lc (invE threeP) (four*four*s*s2 hs) (by unfold D denom moment; cring))
  have G : four≤D*weighted a b c m s hs := cut z (lin2 t C (by unfold D; cring))
  apply cut z
  exact lin (ml p G) (lc (invE z) (-(four*s)) (by unfold D eta; cring))

theorem etaMono (hs : List R) (p : 0≤a) (g : a≤b) : eta a hs≤eta b hs := by
  have x := denP p hs
  have y := denP (tr p g) hs
  apply cut (mul_pos x y)
  exact lin (ml (nn fourP) g)
    (lc (invE x) (-(denom b hs*(four*a))) (lc (invE y) (denom a hs*(four*b))
      (by unfold eta denom; cring)))

-- Equation (2), including a conditioning shift and any lower gain.
theorem tiltMean (l : Box a b c m) (q : ∀ x, x∈hs → 0≤x) (sum : total hs=1)
    {u t z v : R} (pu : 0≤u) (pz : 0≤z) (pv : 0≤v) (w : v≤u*t) :
    eta v hs ≤ u*z+(u*t)*weighted a b c m (u*t) hs :=
  tr (etaMono hs pv w) (tr (etaBound l (tr pv w) q sum) (plusL _ (mn pu pz)))

theorem exampleMean :
    eta 1 [0,1] ≤ 1*0+(1*1)*weighted 0 flat flat flat (1*1) [0,1] :=
  tiltMean singularExample.1.toBox
    (by intro x h; simp at h; rcases h with rfl|rfl; exact refl _; exact zero_le_one)
    (by simp [total,add_zero,zero_add]) zero_le_one (refl _) zero_le_one (eqle (one_mul _).symm)

#print axioms etaBound
#print axioms etaMono
#print axioms tiltMean
#print axioms exampleMean
end Hann.Spectrum
