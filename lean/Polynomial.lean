-- Copyright (c) 2026 dIHlHIb. MIT.
import Cutoffs

namespace Hann

-- Integer polynomial expressions. Equality in divisibility statements
-- is pointwise at every integer, with a polynomial quotient witness.
inductive Poly where
  | C : Int → Poly
  | X : Poly
  | plus : Poly → Poly → Poly
  | minus : Poly → Poly
  | times : Poly → Poly → Poly

namespace Poly

def eval : Poly → Int → Int
  | C a, _ => a
  | X, x => x
  | plus f g, x => eval f x + eval g x
  | minus f, x => -eval f x
  | times f g, x => eval f x * eval g x

def power (f : Poly) : Nat → Poly
  | 0 => C 1
  | n+1 => times (power f n) f

theorem evalPower (f : Poly) (n : Nat) (x : Int) :
    eval (power f n) x = eval f x ^ n := by
  induction n with
  | zero => simp [power,eval]
  | succ n ih => rw [power,eval,ih,Int.pow_succ]

def linear (a : Int) := plus X (C (-a))

theorem line (a x : Int) : eval (linear a) x = x-a := by
  simp only [linear,eval]; omega

-- Synthetic division by X-r. The remainder is f(r).
def quotient (r : Int) : Poly → Poly
  | C _ => C 0
  | X => C 1
  | plus f g => plus (quotient r f) (quotient r g)
  | minus f => minus (quotient r f)
  | times f g => plus (times (quotient r f) g) (times (C (eval f r)) (quotient r g))

theorem divide (f : Poly) (r x : Int) :
    eval f x = eval f r + (x-r)*eval (quotient r f) x := by
  induction f with
  | C a => simp [quotient,eval]
  | X => simp only [quotient,eval,Int.mul_one]; omega
  | plus f g ih ik =>
    simp only [quotient,eval,Int.mul_add]
    omega
  | minus f ih =>
    simp only [quotient,eval,Int.mul_neg]
    omega
  | times f g ih ik =>
    have a := congrArg (fun z => z*eval g x) ih
    have b := congrArg (fun z => eval f r*z) ik
    dsimp only at a b
    rw [Int.add_mul,Int.mul_assoc] at a
    rw [Int.mul_add,Int.mul_left_comm (eval f r) (x-r)] at b
    simp only [quotient,eval,Int.mul_add]
    omega

def jet : Poly → Jet
  | C a => constJ a
  | X => ⟨1,1,0,3⟩
  | plus f g => add (jet f) (jet g)
  | minus f => neg (jet f)
  | times f g => mul (jet f) (jet g)

theorem nodes (f : Poly) : (jet f).a = eval f 1 ∧ (jet f).v = eval f 3 := by
  induction f <;> simp_all only [jet,eval,constJ,add,neg,mul,and_self]

-- Successive remainders at 1 are the unscaled Taylor coefficients.
theorem shift (f : Poly) :
    (jet (quotient 1 f)).a = (jet f).b ∧ (jet (quotient 1 f)).b = (jet f).c := by
  induction f with
  | C a => exact ⟨rfl,rfl⟩
  | X => exact ⟨rfl,rfl⟩
  | plus f g ih ik =>
    simp only [quotient,jet,add,ih.1,ik.1,ih.2,ik.2,and_self]
  | minus f ih => simp only [quotient,jet,neg,ih.1,ih.2,and_self]
  | times f g ih ik =>
    simp only [quotient,jet,add,mul,constJ,ih.1,ik.1,ih.2,ik.2,
      ← (nodes f).1,Int.zero_mul]
    omega

-- Equality away from 1 still determines the value there. Otherwise
-- an integer strictly larger than |f(1)| would divide f(1).
private theorem atOne (f : Poly) (h : ∀ x : Int, x ≠ 1 → eval f x = 0) :
    eval f 1 = 0 := by
  let d : Int := (eval f 1).natAbs + 1
  have pos : 0 < d := by unfold d; omega
  have k := divide f 1 (d+1)
  rw [h _ (by omega),show d+1-1=d by omega] at k
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := d)
  · exact ⟨-eval (quotient 1 f) (d+1),by rw [Int.mul_neg]; omega⟩
  · unfold d; omega

private theorem divideZero (f : Poly) (h : ∀ x : Int, x ≠ 1 → eval f x = 0) :
    ∀ x : Int, x ≠ 1 → eval (quotient 1 f) x = 0 := by
  intro x hx
  have k := divide f 1 x
  rw [h _ hx,atOne f h,Int.zero_add] at k
  exact (Int.mul_eq_zero.mp k.symm).resolve_left (by omega)

theorem jetZero (f : Poly) (h : ∀ x, eval f x = 0) :
    jet f = constJ 0 := by
  have z := divideZero f (fun x _ => h x)
  have a := (nodes f).1.trans (h 1)
  have v := (nodes f).2.trans (h 3)
  have b := (shift f).1.symm.trans ((nodes _).1.trans (atOne _ z))
  have c := (shift f).2.symm.trans ((shift _).1.symm.trans
    ((nodes _).1.trans (atOne _ (divideZero _ z))))
  cases e : jet f
  simp only [e] at a b c v
  simp [constJ,a,b,c,v]

def modulus := times (power (linear 1) 3) (linear 3)

def Multiple (f : Poly) : Prop := ∃ q : Poly, ∀ x, eval f x = eval modulus x * eval q x

theorem divisible (f : Poly) : Multiple f ↔ jet f = constJ 0 := by
  constructor
  · rintro ⟨q,h⟩
    have z := jetZero (plus f (minus (times modulus q))) (by
      intro x
      rw [eval,eval,eval,h x,Int.add_right_neg])
    rw [jet,jet,jet,show jet modulus = constJ 0 by rfl] at z
    simpa only [add,neg,mul,constJ,Int.zero_mul,Int.add_zero,Int.neg_zero] using z
  · intro h
    let u := quotient 1 f
    let w := quotient 1 u
    let t := quotient 1 w
    have a : eval f 1 = 0 := by rw [← (nodes f).1,h]; rfl
    have b : eval u 1 = 0 := by rw [← (nodes u).1, (shift f).1,h]; rfl
    have c : eval w 1 = 0 := by rw [← (nodes w).1, (shift u).1,(shift f).2,h]; rfl
    have v : eval f 3 = 0 := by rw [← (nodes f).2,h]; rfl
    have form (x : Int) : eval f x = (x-1)*((x-1)*((x-1)*eval t x)) := by
      rw [divide f 1 x,a,Int.zero_add,divide u 1 x,b,Int.zero_add,divide w 1 x,c,Int.zero_add]
    have k := form 3
    rw [v,show (3:Int)-1=2 by decide] at k
    have zero : eval t 3 = 0 := by omega
    refine ⟨quotient 3 t,?_⟩
    intro x
    rw [form,divide t 3 x,zero,Int.zero_add,modulus,eval,evalPower,line,line]
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc]

#print axioms evalPower
#print axioms divide
#print axioms nodes
#print axioms shift
#print axioms jetZero
#print axioms divisible
end Poly
end Hann
