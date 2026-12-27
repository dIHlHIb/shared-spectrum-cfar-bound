import Spectrum
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField Flow
namespace Hann.Spectrum

variable {a b c m e : R}

theorem meet {x y : R} (p : 0<x) (q : 0<y) : ∃ t, 0<t ∧ t<x ∧ t<y := by
  rcases le_total x y with l|l
  · obtain ⟨t,z,w⟩ := exists_half p
    have h : t<x := by rw [← w]; exact ltadd _ z
    exact ⟨t,z,h,lt_of_lt_of_le h l⟩
  obtain ⟨t,z,w⟩ := exists_half q
  have h : t<y := by rw [← w]; exact ltadd _ z
  exact ⟨t,z,lt_of_lt_of_le h l,h⟩

theorem Sorted.small (h : Sorted a b c m) (l : a<c) : a<1 := by
  intro w
  have k := tr w h.ab
  have g := add_lt_add (lt_of_le_of_lt w l) (tr w (tr h.ab (tr h.bc h.cm)))
  apply add_lt_add g (add_le_add w k)
  exact eqle (by exact lc h.trace 1 (by unfold mass four two; cring))

theorem Sorted.large (h : Sorted a b c m) (l : a<c) : two<three*c := by
  intro w
  have z := add_lt_add l h.bc
  have t : a+b+c+m<c+c+c+two := add_lt_add (add_lt_add z (refl _)) h.cap
  apply t
  exact lin w (by
    have g := h.trace
    unfold mass four two at g
    unfold three two
    exact lc g 1 (by cring))

structure PairMove (a b c m e x y : R) : Prop where
  feasible : Box x b c y
  small : a-x<e ∧ y-m<e
  order : 0<x ∧ x<a ∧ m<y
  sum : x+y=a+m
  gain : x*y<a*m

theorem pair (h : Sorted a b c m) (slack : moment a b c m<four*four) (p : 0<e) :
    ∃ x y, PairMove a b c m e x y := by
  have z : 0<a := by
    apply lt_of_le_of_ne h.nn
    intro v
    have k : Box b c m a := ⟨h.nb,h.nc,h.nm,h.nn,
      by unfold mass; exact lc h.trace 1 (by unfold mass; cring),
      lin h.bound (by unfold moment; cring)⟩
    have w := (k.faces (.inl v.symm)).2.2
    exact slack (eqle (lc w (-1) (by unfold moment; cring)))
  obtain ⟨d,q,u,w⟩ := exists_small (two*three*(m-a+1)) (sub_pos slack)
  obtain ⟨r,v,r1,r2⟩ := meet z p
  obtain ⟨t,y,f,g⟩ := meet v q
  have m0 := sub_nonneg (tr h.ab (tr h.bc h.cm))
  have bound : moment (a-t) b c (m+t)≤four*four := by
    have T := mr (nn g) (mn (mn (nn twoP) (nn threeP)) (add_nonneg m0 zero_le_one))
    have H := ml (mn (nn y) (mn (nn twoP) (nn threeP))) (tr (nn g) u)
    exact lin2 (add_le_add T H) (nn w) (by unfold moment two; cring)
  exact ⟨a-t,m+t,⟨⟨nn (sub_pos (lt_trans f r1)),h.nb,h.nc,add_nonneg h.nm (nn y),
    lc h.trace 1 (by unfold mass; cring),bound⟩,
    ⟨by rw [show a-(a-t)=t by cring]; exact lt_trans f r2,
     by rw [show m+t-m=t by cring]; exact lt_trans f r2⟩,
    ⟨sub_pos (lt_trans f r1),lt_of y (by cring),ltadd _ y⟩,by cring,
    lt_of (mul_pos y (add_pos y m0)) (by cring)⟩⟩

-- Choose t,v positive so the increments t, -(t+v), v on a,c,m
-- preserve their squared sum. This includes the double root c=m.
theorem rotate (ac : a<c) (cm : c≤m) (p : 0<e) :
    ∃ t v, 0<t ∧ 0<v ∧ t+v≤e ∧
      t*t+v*v+t*v=t*(c-a)-v*(m-c) := by
  let r := (m-c+e)*inv (c-a)
  have pr : 0<r := mul_pos (by rw [add_comm]; exact add_pos p (sub_nonneg cm)) (inv_pos (sub_pos ac))
  have E : r*(c-a)=m-c+e := lc (invE (sub_pos ac)) (m-c+e) (by unfold r; cring)
  let D := r*r+r+1
  have pd : 0<D := add_pos (add_pos (mul_pos pr pr) (nn pr)) zero_le_one
  let v := e*inv D
  have pv : 0<v := mul_pos p (inv_pos pd)
  have V : D*v=e := lc (invE pd) e (by unfold v; cring)
  refine ⟨r*v,v,mul_pos pr pv,pv,?_,?_⟩
  · exact le_of (mn (mul_self_nonneg r) (nn pv)) (lc V (-1) (by unfold D; cring))
  exact lc V v (lc E (-v) (by unfold D; cring))

def second (a c m : R) := a*c+a*m+c*m
def cubic (a c m x : R) := (x-a)*(x-c)*(x-m)
structure TripleMove (a b c m e x y z : R) : Prop where
  feasible : Box x b y z
  small : x-a<e ∧ c-y<e ∧ z-m<e
  order : a<x ∧ x<y ∧ y<c ∧ m<z
  signs : 0<x ∧ x<1 ∧ two<three*y
  sum : x+y+z=a+c+m
  pairs : second x y z=second a c m
  squares : moment x b y z=moment a b c m
  gain : a*c*m<x*y*z
  roots : ∀ s, cubic x y z s=cubic a c m s-(x*y*z-a*c*m)

theorem triple (h : Sorted a b c m) (l : a<c) (p : 0<e) :
    ∃ x y z, TripleMove a b c m e x y z := by
  obtain ⟨k,o,w⟩ := exists_half (sub_pos l)
  obtain ⟨d,f,_,g⟩ := exists_small three (sub_pos (h.large l))
  obtain ⟨q,u,qe,qk⟩ := meet p o
  obtain ⟨j,v,jd,ja⟩ := meet f (sub_pos (h.small l))
  obtain ⟨r,pr,rq,rj⟩ := meet u v
  obtain ⟨t,b',pt,pb,s,z⟩ := rotate l h.cm pr
  have tt := tr (plusR _ (nn pb)) s
  have bb := tr (plusL _ (nn pt)) s
  have X := ltadd a pt
  have Y : c-(t+b')<c := lt_of (add_pos pt (nn pb)) (by cring)
  have Z := ltadd m pb
  have r2 : r+r<c-a := by rw [← w]; exact add_lt_add (lt_trans rq qk) (nn (lt_trans rq qk))
  have xy : a+t<c-(t+b') :=
    lt_of (sub_pos (lt_of_le_of_lt (add_le_add tt s) r2)) (by cring)
  have x1 : a+t<1 := lt_of (sub_pos (lt_of_le_of_lt tt (lt_trans rj ja))) (by cring)
  have y1 : two<three*(c-(t+b')) := by
    exact lt_of (sub_pos (lt_of_le_of_lt (mr (tr s (nn (lt_trans rj jd))) (nn threeP)) g)) (by cring)
  have pos := lt_of_le_of_lt h.nn X
  have neq : moment (a+t) b (c-(t+b')) (m+b')=moment a b c m :=
    lc z (two*three) (by unfold moment two; cring)
  have eq : second (a+t) (c-(t+b')) (m+b')=second a c m := lc z (-1) (by unfold second; cring)
  have move : ∀ s, cubic (a+t) (c-(t+b')) (m+b') s =
      cubic a c m s-((a+t)*(c-(t+b'))*(m+b')-a*c*m) :=
    fun s => lc eq s (by unfold cubic second; cring)
  have gx : a*c*m<(a+t)*(c-(t+b'))*(m+b') := by
    have az := lt_trans (lt_trans X xy) (lt_trans Y (lt_of_le_of_lt h.cm Z))
    exact lt_of (mul_pos (mul_pos pt (sub_pos (lt_trans X xy))) (sub_pos az))
      (lc (move a) 1 (by unfold cubic; cring))
  have er := lt_trans rq qe
  refine ⟨a+t,c-(t+b'),m+b',⟨⟨nn pos,h.nb,nn (lt_trans pos xy),nn (lt_of_le_of_lt h.nm Z),
    lc h.trace 1 (by unfold mass; cring),tr (eqle neq) h.bound⟩,?_,⟨X,xy,Y,Z⟩,⟨pos,x1,y1⟩,
    by cring,eq,neq,gx,move⟩⟩
  rw [show a+t-a=t by cring,show c-(c-(t+b'))=t+b' by cring,show m+b'-m=b' by cring]
  exact ⟨lt_of_le_of_lt tt er,lt_of_le_of_lt s er,lt_of_le_of_lt bb er⟩

#print axioms pair
#print axioms rotate
#print axioms triple
end Hann.Spectrum
