-- Copyright (c) 2026 dIHlHIb. MIT.
import Std

namespace Hann

/- Section 6. Modulo (x-1)^3 (x-3), store the constant, linear and
quadratic Taylor coefficients at 1, then the value at 3. -/
structure Jet where
  a : Int
  b : Int
  c : Int
  v : Int

def constJ (z : Int) : Jet := ⟨z,0,0,z⟩
def add (x y : Jet) : Jet := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.v+y.v⟩
def neg (x : Jet) : Jet := ⟨-x.a,-x.b,-x.c,-x.v⟩
def mul (x y : Jet) : Jet :=
  ⟨x.a*y.a, x.a*y.b+x.b*y.a, x.a*y.c+x.b*y.b+x.c*y.a, x.v*y.v⟩
def square (x : Jet) := mul x x

def B : Int := 192 * 100000000

def entry (z : Int) (i j : Nat) : Jet :=
  match (i-j)+(j-i) with
  | 0 => ⟨B+6*z, B, 0, 3*B+6*z⟩
  | 1 => constJ (-4*z)
  | 2 => constJ z
  | _ => constJ 0

-- First-row Laplace expansion. Alternate signs by subtracting the
-- remaining expansion. Skip zero entries outside the strip band.
def expand (z : Int) (i : Nat) (minor : List Nat → Jet)
    (left : List Nat) : List Nat → Jet
  | [] => constJ 0
  | j :: js =>
    let a := if i ≤ j+2 ∧ j ≤ i+2 then
        mul (entry z i j) (minor (left ++ js)) else constJ 0
    add a (neg (expand z i minor (left ++ [j]) js))

-- A column already more than two behind this row is identically zero.
def laplace (z : Int) : Nat → Nat → List Nat → Jet
  | 0, _, _ => constJ 1
  | n+1, i, cols =>
    if cols.headD i + 2 < i then constJ 0
    else expand z i (laplace z n (i+1)) [] cols

def strip (z : Int) := laplace z 16 0 (List.range 16)

-- Two strips, receiver scales 3,1,1,1. Numerator B^128 x^131.
def denominator (p : Nat) : Jet :=
  let a := square (strip p)
  mul (square (strip (3*p))) (mul a (square a))

def numerator : Jet :=
  let t := B^128
  ⟨t,131*t,8515*t,3^131*t⟩

/- The cubic is (u + v (x-1) + w (x-1)^2 + lead (x-1)^3) / den.
Its leading coefficient is unchanged by translation. -/
structure Cubic where
  u : Int
  v : Int
  w : Int
  lead : Int
  den : Int

def atThree (r : Cubic) := r.u + 2*r.v + 4*r.w + 8*r.lead

def Matches (d n : Jet) (r : Cubic) : Prop :=
  0 < r.den ∧
  d.a*r.u = n.a*r.den ∧
  d.a*r.v + d.b*r.u = n.b*r.den ∧
  d.a*r.w + d.b*r.v + d.c*r.u = n.c*r.den ∧
  d.v*atThree r = n.v*r.den

instance (d n : Jet) (r : Cubic) : Decidable (Matches d n r) := by
  unfold Matches
  infer_instance

def solve (d n : Jet) : Cubic :=
  let x := d.a
  let u := x*x*n.a
  let b := x*n.b - d.b*n.a
  let v := x*b
  let w := x*x*n.c - d.b*b - x*d.c*n.a
  let t := x*x*x
  let g := 8*d.v
  ⟨g*u,g*v,g*w,n.v*t - d.v*(u + 2*v + 4*w),g*t⟩

def certificate (p k : Nat) (failing : Bool) : Bool :=
  let d := denominator p
  let r := solve d numerator
  decide (0 < d.a ∧ 0 < d.v ∧ Matches d numerator r ∧
    (if failing then r.den < k*r.lead else k*r.lead < r.den))

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

-- Compare two solutions with different denominators.
private theorem scaled {x y n a b : Int} (h : x = n*a) (k : y = n*b) :
    x*b = y*a := by rw [h,k,Int.mul_right_comm]

theorem uniqueLead {d n : Jet} {r s : Cubic} (ha : 0 < d.a) (hv : 0 < d.v)
    (hr : Matches d n r) (hs : Matches d n s) :
    r.lead*s.den = s.lead*r.den := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := hr
  obtain ⟨_,k₁,k₂,k₃,k₄⟩ := hs
  have z : d.a ≠ 0 := by omega
  have u := scaled h₁ k₁
  rw [Int.mul_assoc, Int.mul_assoc d.a s.u] at u
  have hu := Int.eq_of_mul_eq_mul_left z u
  have v := scaled h₂ k₂
  simp only [Int.add_mul, Int.mul_assoc, hu] at v
  have hv' : r.v*s.den = s.v*r.den := by
    apply Int.eq_of_mul_eq_mul_left z
    omega
  have w := scaled h₃ k₃
  simp only [Int.add_mul, Int.mul_assoc, hu, hv'] at w
  have hw : r.w*s.den = s.w*r.den := by
    apply Int.eq_of_mul_eq_mul_left z
    omega
  have t := scaled h₄ k₄
  rw [Int.mul_assoc, Int.mul_assoc d.v (atThree s)] at t
  have ht := Int.eq_of_mul_eq_mul_left (a := d.v) (by omega) t
  simp only [atThree, Int.add_mul, Int.mul_assoc, hu, hv', hw] at ht
  omega

abbrev Side (k : Nat) (fail : Bool) (r : Cubic) :=
  if fail then r.den < k*r.lead else k*r.lead < r.den

def Endpoint (p k : Nat) (fail : Bool) : Prop :=
  (∃ r, Matches (denominator p) numerator r) ∧
  ∀ r, Matches (denominator p) numerator r → Side k fail r

theorem sound {p k : Nat} {fail : Bool} (h : certificate p k fail = true) :
    Endpoint p k fail := by
  unfold certificate at h
  let d := denominator p
  let r := solve d numerator
  have cert : 0 < d.a ∧ 0 < d.v ∧ Matches d numerator r ∧ Side k fail r :=
    of_decide_eq_true h
  obtain ⟨ha,hv,hr,hs⟩ := cert
  refine ⟨⟨r,hr⟩, ?_⟩
  intro s ht
  have e := uniqueLead ha hv hr ht
  unfold Side at hs ⊢
  cases fail
  · have l := Int.mul_lt_mul_of_pos_right (show (k:Int)*r.lead < r.den from hs) ht.1
    rw [Int.mul_assoc, e, ← Int.mul_assoc, Int.mul_comm r.den] at l
    exact Int.lt_of_mul_lt_mul_right l (Int.le_of_lt hr.1)
  · have l := Int.mul_lt_mul_of_pos_right (show r.den < (k:Int)*r.lead from hs) ht.1
    rw [Int.mul_assoc, e, ← Int.mul_assoc, Int.mul_comm r.den] at l
    exact Int.lt_of_mul_lt_mul_right l (Int.le_of_lt hr.1)

-- All four conclusions include existence and apply to every solution.
theorem lowFail : Endpoint 575333024 10000 true := by
  apply sound
  decide +kernel

theorem lowSafe : Endpoint 575333025 10000 false := by
  apply sound
  decide +kernel

theorem highFail : Endpoint 864674471 1000000 true := by
  apply sound
  decide +kernel

theorem highSafe : Endpoint 864674472 1000000 false := by
  apply sound
  decide +kernel

#print axioms uniqueLead
#print axioms sound
#print axioms lowFail
#print axioms lowSafe
#print axioms highFail
#print axioms highSafe
end Hann

namespace Hann

-- The two analytic inputs at grid level are monotonicity of safety
-- and identification with the extremal cubic at the two ticks only.
def AtLimit (t k : Nat) : Prop :=
  ∀ r, Matches (denominator t) numerator r → (k:Int)*r.lead ≤ r.den

theorem grid {a k : Nat} (bad : Endpoint a k true) (good : Endpoint (a+1) k false)
    (safe : Nat → Prop) (mono : ∀ i j, i ≤ j → safe i → safe j)
    (left : safe a ↔ AtLimit a k) (right : safe (a+1) ↔ AtLimit (a+1) k)
    (t : Nat) : safe t ↔ a+1 ≤ t := by
  constructor
  · intro h
    apply Nat.lt_of_not_le
    intro le
    obtain ⟨r,hr⟩ := bad.1
    exact Int.not_le_of_gt (bad.2 r hr) (left.mp (mono t a le h) r hr)
  · intro h
    apply mono (a+1) t h
    exact right.mpr fun r hr => Int.le_of_lt (good.2 r hr)

-- Consistency example for either crossing.
theorem stepExample {a k : Nat} (bad : Endpoint a k true) (good : Endpoint (a+1) k false) :
    ∃ safe : Nat → Prop, (∀ i j, i ≤ j → safe i → safe j) ∧
      (safe a ↔ AtLimit a k) ∧ (safe (a+1) ↔ AtLimit (a+1) k) := by
  refine ⟨fun t => a < t, fun i j h hi => Nat.lt_of_lt_of_le hi h, ?_, ?_⟩
  · obtain ⟨r,hr⟩ := bad.1
    exact ⟨fun h => False.elim (Nat.lt_irrefl a h),
      fun h => False.elim (Int.not_le_of_gt (bad.2 r hr) (h r hr))⟩
  · exact ⟨fun _ r hr => Int.le_of_lt (good.2 r hr), fun _ => Nat.lt_succ_self a⟩

theorem firstGrid (safe : Nat → Prop) (mono : ∀ i j, i ≤ j → safe i → safe j)
    (left : safe 575333024 ↔ AtLimit 575333024 10000)
    (right : safe 575333025 ↔ AtLimit 575333025 10000)
    (t : Nat) : safe t ↔ 575333025 ≤ t :=
  grid lowFail lowSafe safe mono left right t
theorem secondGrid (safe : Nat → Prop) (mono : ∀ i j, i ≤ j → safe i → safe j)
    (left : safe 864674471 ↔ AtLimit 864674471 1000000)
    (right : safe 864674472 ↔ AtLimit 864674472 1000000)
    (t : Nat) : safe t ↔ 864674472 ≤ t :=
  grid highFail highSafe safe mono left right t
#print axioms grid
#print axioms stepExample
#print axioms firstGrid
#print axioms secondGrid
end Hann
