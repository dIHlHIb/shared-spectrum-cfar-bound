import GridReals
/- Closed intervals, estimates and finite subdivision over the Cauchy reals. -/
noncomputable section
open RelRoots RelRoots.CRing RelRoots.OField RelRoots.AbsField
namespace Flow

abbrev R := RelRoots.Real
abbrev inv := Fld.inv (F := R)
abbrev In (l r t : R) := l ≤ t ∧ t ≤ r
structure Seg (l r a b : R) : Prop where
  lo : l ≤ a
  ord : a ≤ b
  hi : b ≤ r

variable {a b c d e f g x y u v l r : R}
theorem tr (h : a ≤ b) (k : b ≤ c) : a ≤ c := le_trans _ _ _ h k
theorem nn (h : a < b) : a ≤ b := le_of_lt h
theorem refl (a : R) : a ≤ a := le_refl a
theorem mn (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a*b := mul_nonneg _ _ h k
theorem ml (h : 0 ≤ a) (k : b ≤ c) : a*b ≤ a*c := mul_le_mul_left h k
theorem mr (h : a ≤ b) (k : 0 ≤ c) : a*c ≤ b*c := by
  rw [mul_comm a, mul_comm b]; exact ml k h
theorem cut (h : 0 < a) (k : a*b ≤ a*c) : b ≤ c :=
  Classical.byContradiction fun bad => mul_lt_mul_left h (not_le.mp bad) k
theorem eqle (h : a = b) : a ≤ b := le_of_eq h
theorem lin (h : a ≤ b) (k : d-c = b-a) : c ≤ d := le_of (sub_nonneg h) k
theorem lin2 (h : a ≤ b) (j : c ≤ d) (k : f-e = b-a + (d-c)) : e ≤ f :=
  le_of (add_nonneg (sub_nonneg h) (sub_nonneg j)) k
theorem lower (h : a ≤ b) (j : c ≤ d) : a-d ≤ b-c := lin2 h j (by cring)
theorem plusR (x : R) (h : 0 ≤ a) : x ≤ x+a := le_of h (by cring)
theorem plusL (x : R) (h : 0 ≤ a) : x ≤ a+x := le_of h (by cring)
theorem absP (h : 0 ≤ a) : abs a = a := aabs_of_nonneg h
theorem az (x : R) : abs (x-x) = 0 := by rw [show x-x=0 by cring,abs_zero]
theorem mag (x : R) : x ≤ abs x := le_aabs x
theorem magN (x : R) : -x ≤ abs x := neg_le_aabs x
theorem bound (h : x ≤ a) (k : -x ≤ a) : abs x ≤ a := aabs_le h k
theorem tri (h : abs x ≤ a) (k : abs y ≤ b) (eq : c = x+y) : abs c ≤ a+b :=
  by rw [eq]; exact tr (abs_add _ _) (add_le_add h k)
theorem span (h : abs (x-y) ≤ a) (k : abs (y-u) ≤ b) : abs (x-u) ≤ a+b :=
  tri h k (by cring)
theorem reverse (h : abs (x-y) ≤ a) : abs (y-x) ≤ a := by rw [abs_sub_comm]; exact h
theorem shrink (h : ∀ ε : R, 0 < ε → a ≤ b+ε) : a ≤ b := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,p,e⟩ := exists_half (sub_pos (not_le.mp bad))
  exact p (le_of (sub_nonneg (h t p)) (lc e (-1) (by cring)))
theorem absZ (h : abs x ≤ 0) : x=0 := abs_eq_zero _ (le_antisymm _ _ h (abs_nonneg _))
theorem invE (p : 0 < x) : x*inv x=1 := Fld.mul_inv x (ne_of_gt p)
theorem sub0 (x : R) : x-0=x := by cring
theorem subSelf (x : R) : x-x=0 := by cring
theorem nz (p : 0 < a) : 0 ≤ inv a := nn (inv_pos p)
theorem ltadd (x : R) (p : 0 < a) : x < x+a := lt_of p (by cring)
theorem halfLE (p : 0 ≤ x) (e : x+x=y) : x ≤ y := by rw [← e]; exact plusR _ p

theorem Seg.left (h : Seg l r a b) : In l r a := ⟨h.lo,tr h.ord h.hi⟩
theorem Seg.right (h : Seg l r a b) : In l r b := ⟨tr h.lo h.ord,h.hi⟩
theorem Seg.trans (h : Seg l r a b) (w : Seg a b c d) : Seg l r c d :=
  ⟨tr h.lo w.lo,w.ord,tr w.hi h.hi⟩
theorem Seg.size (h : Seg l r a b) : b-a ≤ r-l := lower h.hi h.lo
theorem Seg.atPoint (h : Seg l r a b) (w : In a b x) : In l r x :=
  ⟨tr h.lo w.1,tr w.2 h.hi⟩
theorem Seg.self (o : a ≤ b) : Seg a b a b := ⟨refl _,o,refl _⟩

-- A local construction stable under concatenation works on the whole
-- interval. Each step adds a segment of length δ except for a possible shorter end.
theorem subdivide {P : R → R → Prop} (ord : l ≤ r)
    (small : ∃ δ : R, 0 < δ ∧ ∀ a b, Seg l r a b → b-a ≤ δ → P a b)
    (glue : ∀ a b c, Seg l r a b → Seg l r b c → P a b → P b c → P a c) : P l r := by
  obtain ⟨δ,p,h⟩ := small
  obtain ⟨n,q⟩ := arch' (a := r-l) p
  suffices ∀ j : Nat, ∀ a b, Seg l r a b → b-a ≤ nc j * δ → P a b from
    this n l r (.self ord) (nn q)
  intro j
  induction j with
  | zero =>
    intro a b z m
    exact h a b z (tr m (tr (eqle (zero_mul _)) (nn p)))
  | succ j ih =>
    intro a b z m
    by_cases e : b-a ≤ δ
    · exact h a b z e
    have o : a+δ ≤ b := lin (nn (not_le.mp e)) (by cring)
    have g : a ≤ a+δ := plusR _ (nn p)
    have v : Seg l r a (a+δ) := ⟨z.lo,g,tr o z.hi⟩
    have w : Seg l r (a+δ) b := ⟨tr z.lo g,o,z.hi⟩
    exact glue a _ b v w (h _ _ v (eqle (by cring))) (ih _ _ w
      (lin (show b-a ≤ (nc j + 1)*δ from m) (by cring)))

def mesh (n : Nat) : R := inv (nc (n+1))
theorem meshP (n : Nat) : 0 < mesh n := inv_pos (nc_pos (Nat.succ_pos _))
theorem fine (p : 0 < e) : ∃ N, ∀ n, N ≤ n → mesh n ≤ e := by
  obtain ⟨N,q⟩ := arch' (a := 1) p
  refine ⟨N,fun n hn => cut (nc_pos (Nat.succ_pos n)) ?_⟩
  unfold mesh
  rw [invE (nc_pos (Nat.succ_pos _))]
  exact tr (nn q) (mr (nc_le (by omega)) (nn p))

theorem margin (A : R) (p : 0 < e) : ∃ δ : R, 0 < δ ∧ δ*A ≤ e := by
  obtain ⟨d,h,_,z⟩ := exists_small A p
  exact ⟨d,h,nn z⟩

#print axioms subdivide
#print axioms fine
end Flow
