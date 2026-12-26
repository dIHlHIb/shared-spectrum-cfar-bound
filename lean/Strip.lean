-- Copyright (c) 2026 dIHlHIb. MIT.
import Polynomial

namespace Hann.Poly

-- The polynomial strip is B X I + z J. Here z=p times the scale.
def cell (z : Int) (i j : Nat) : Poly :=
  match (i-j)+(j-i) with
  | 0 => plus (times (C B) X) (C (6*z))
  | 1 => C (-4*z)
  | 2 => C z
  | _ => C 0

-- Unpruned first-row Laplace expansion, with alternating signs.
def cofactors (z : Int) (i : Nat) (minor : List Nat → Poly)
    (left : List Nat) : List Nat → Poly
  | [] => C 0
  | j::js => plus (times (cell z i j) (minor (left ++ js)))
      (minus (cofactors z i minor (left ++ [j]) js))

def det (z : Int) : Nat → Nat → List Nat → Poly
  | 0, _, _ => C 1
  | n+1, i, cols => cofactors z i (det z n (i+1)) [] cols

def stripP (z : Int) := det z 16 0 (List.range 16)
def twice (f : Poly) := times f f

def D (p : Nat) :=
  let a := twice (stripP p)
  times (twice (stripP (3*p))) (times a (twice a))

def N := times (power X 131) (C (B^128))

theorem cellJet (z : Int) (i j : Nat) : jet (cell z i j) = entry z i j := by
  unfold cell entry
  generalize (i-j)+(j-i) = n
  cases n with
  | zero => simp only [jet,mul,add,constJ,Int.mul_zero,Int.mul_one,Int.zero_mul,
      Int.zero_add,Int.add_zero,Int.mul_comm B 3]
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n <;> rfl

private theorem outside (z : Int) (i j : Nat) (h : ¬ (i ≤ j+2 ∧ j ≤ i+2)) :
    jet (cell z i j) = constJ 0 := by
  unfold cell
  split <;> first | omega | rfl

private theorem zeroLeft (a : Jet) : mul (constJ 0) a = constJ 0 := by
  simp [mul,constJ]
private theorem zeroRight (a : Jet) : mul a (constJ 0) = constJ 0 := by
  simp [mul,constJ]

-- If k is already too far left, every term either uses a zero cell
-- there or leaves k in a smaller minor.
private theorem dead (z : Int) (n i : Nat) (cols : List Nat) (len : cols.length=n)
    (k : Nat) (hk : k ∈ cols) (far : k+2<i) :
    jet (det z n i cols) = constJ 0 := by
  induction n generalizing i cols with
  | zero =>
    have : cols = [] := List.eq_nil_of_length_eq_zero len
    simp [this] at hk
  | succ n ih =>
    have go (left rest : List Nat) (length : left.length+rest.length=n+1)
        (mem : k ∈ left ++ rest) :
        jet (cofactors z i (det z n (i+1)) left rest) = constJ 0 := by
      induction rest generalizing left with
      | nil => rfl
      | cons j js rec =>
        have tail := rec (left ++ [j]) (by simp at length ⊢; omega)
          (by simpa [List.append_assoc] using mem)
        rw [cofactors,jet,jet,jet,tail]
        by_cases e : k=j
        · rw [outside z i j (by omega),zeroLeft]; rfl
        · have keep : k ∈ left ++ js := by
            simp only [List.mem_append,List.mem_cons] at mem ⊢
            exact mem.elim Or.inl (fun h => Or.inr (h.resolve_left e))
          rw [ih (i+1) (left ++ js) (by simp at length ⊢; omega) keep (by omega),zeroRight]
          rfl
    rw [det]
    exact go [] cols (by simp [len]) hk

-- Neither band pruning nor dropping late columns affects the four
-- polynomial residues, for any square minor in this recursion.
theorem laplaceJet (z : Int) (n i : Nat) (cols : List Nat) (len : cols.length=n) :
    jet (det z n i cols) = laplace z n i cols := by
  induction n generalizing i cols with
  | zero => rfl
  | succ n ih =>
    rw [laplace]
    split
    next far =>
      apply dead z _ i cols len (cols.headD i) _ far
      cases cols with
      | nil => simp at len
      | cons j js => simp
    next =>
      have go (left rest : List Nat) (length : left.length+rest.length=n+1) :
          jet (cofactors z i (det z n (i+1)) left rest) =
            expand z i (laplace z n (i+1)) left rest := by
        induction rest generalizing left with
        | nil => rfl
        | cons j js rec =>
          rw [cofactors,jet,jet,jet,expand,rec (left ++ [j]) (by simp at length ⊢; omega)]
          split
          · rw [cellJet,ih (i+1) (left ++ js) (by simp at length ⊢; omega)]
          next h => rw [outside z i j h,zeroLeft]
      rw [det]
      exact go [] cols (by simp [len])

theorem stripJet (z : Int) : jet (stripP z) = strip z :=
  laplaceJet z 16 0 _ (List.length_range (n := 16))

theorem denominatorJet (p : Nat) : jet (D p) = denominator p := by
  simp only [D,twice,jet,stripJet,denominator,square]

theorem powerJet (n : Nat) :
    let j := jet (power X n)
    j.a = 1 ∧ j.b = n ∧ 2*j.c = (n:Int)*(n-1 : Int) ∧ j.v = 3^n := by
  induction n with
  | zero => simp [power,jet,constJ]
  | succ n ih =>
    obtain ⟨a,b,c,v⟩ := ih
    simp only [power,jet,mul,a,b,v,Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero,
      Int.ofNat_succ,Int.pow_succ]
    rw [Int.mul_sub, Int.mul_one] at c
    rw [show (n:Int)+1-1=(n:Int) by omega,Int.add_mul,Int.one_mul]
    rw [Int.mul_add,c]
    exact ⟨trivial,Int.add_comm _ _,by omega,trivial⟩

theorem numeratorJet : jet N = numerator := by
  have h : jet (power X 131) = ⟨1,131,8515,3^131⟩ := by
    obtain ⟨a,b,c,v⟩ := powerJet 131
    cases e : jet (power X 131)
    rw [e] at a b c v
    simp only [Jet.mk.injEq] at *
    omega
  rw [N,jet,h,jet]
  simp only [numerator,mul,constJ,Int.mul_zero,Int.one_mul,Int.zero_add]

#print axioms cellJet
#print axioms laplaceJet
#print axioms stripJet
#print axioms denominatorJet
#print axioms numeratorJet
end Hann.Poly
