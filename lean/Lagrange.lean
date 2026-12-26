-- Copyright (c) 2026 dIHlHIb. MIT.
import Polynomial

namespace Hann.Poly

-- The coefficient of X^n is obtained by n divisions by X.
def coeff : Nat → Poly → Int
  | 0, f => eval f 0
  | n+1, f => coeff n (quotient 0 f)

theorem coeffPlus (f g : Poly) (n : Nat) :
    coeff n (plus f g) = coeff n f + coeff n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => exact ih (quotient 0 f) (quotient 0 g)

theorem coeffScale (n : Nat) (a : Int) (g : Poly) :
    coeff n (times (C a) g) = a * coeff n g := by
  induction n generalizing a g with
  | zero => rfl
  | succ n ih =>
    rw [coeff,quotient,coeffPlus,quotient,eval,ih,ih,Int.zero_mul,Int.zero_add,coeff]

def factor (a : Int) (f : Poly) : Poly :=
  plus (times X f) (times (C (-a)) f)

theorem evalFactor (a : Int) (f : Poly) (x : Int) :
    eval (factor a f) x = (x-a)*eval f x := by
  simp only [factor,eval,Int.sub_mul,Int.neg_mul]; omega

theorem coeffFactor (n : Nat) (a : Int) (f : Poly) :
    coeff (n+1) (factor a f) = coeff n f - a*coeff (n+1) f := by
  rw [factor,coeffPlus,coeffScale,coeff,quotient,quotient,eval,coeffPlus,coeffScale,
    coeffScale,Int.one_mul,Int.zero_mul,Int.add_zero,Int.neg_mul]
  omega

def vanish : List Int → Poly
  | [] => C 1
  | a::l => factor a (vanish l)

-- Sum of w_i times P(X)/(X-v_i). All w_i use a common denominator.
def blend (w : Int → Int) : List Int → Poly
  | [] => C 0
  | a::l => plus (times (C (w a)) (vanish l)) (factor a (blend w l))

theorem roots {x : Int} {l : List Int} (h : x ∈ l) : eval (vanish l) x = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [vanish,evalFactor]
    rcases List.mem_cons.mp h with e|e
    · rw [e,Int.sub_self,Int.zero_mul]
    · rw [ih e,Int.mul_zero]

theorem atNode (w : Int → Int) {l : List Int} {x : Int} (h : x ∈ l) :
    eval (blend w l) x = w x * eval (vanish (l.erase x)) x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [blend,eval,eval,eval,evalFactor]
    by_cases eq : a=x
    · subst a
      simp
    · have mem := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      rw [roots mem,ih mem,List.erase_cons_tail (by simp [eq]),vanish,evalFactor,
        Int.mul_zero,Int.zero_add,Int.mul_left_comm]

private theorem constantZero (n : Nat) : coeff n (C 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem monic (l : List Int) (n : Nat) (hn : l.length ≤ n) :
    coeff n (vanish l) = if l.length=n then 1 else 0 := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n => exact constantZero n
  | cons a l ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [List.length_cons] at hn ⊢
      rw [vanish,coeffFactor,ih n (by omega),ih (n+1) (by omega),if_neg
        (show ¬ l.length = n+1 by omega),Int.mul_zero,Int.sub_zero]
      simp

theorem leadingBlend (w : Int → Int) (l : List Int) (n : Nat) (hn : l.length ≤ n+1) :
    coeff n (blend w l) = if l.length=n+1 then (l.map w).sum else 0 := by
  induction l generalizing n with
  | nil => simp [blend,constantZero]
  | cons a l ih =>
    rw [List.length_cons] at hn ⊢
    rw [blend,coeffPlus,coeffScale,monic l n (by omega)]
    cases n with
    | zero =>
      have e : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst l
      simp [coeff,evalFactor,blend,eval]
    | succ n =>
      rw [coeffFactor,ih n (by omega),ih (n+1) (by omega),
        if_neg (show ¬ l.length = n+1+1 by omega)]
      by_cases e : l.length = n+1 <;> simp [e]

theorem factorRoots (l : List Int) (h : l.Nodup) (f : Poly)
    (z : ∀ a ∈ l, eval f a = 0) :
    ∃ q, ∀ x, eval f x = eval (vanish l) x * eval q x := by
  induction l generalizing f with
  | nil => exact ⟨f,fun x => by simp [vanish,eval]⟩
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    have form (x : Int) : eval f x = (x-a)*eval (quotient a f) x := by
      rw [divide f a x,z a (by simp),Int.zero_add]
    have zs (x : Int) (hx : x ∈ l) : eval (quotient a f) x = 0 := by
      have e := form x
      rw [z x (by simp [hx])] at e
      have ne : x ≠ a := fun eq => ha (eq ▸ hx)
      exact (Int.mul_eq_zero.mp e.symm).resolve_left (by omega)
    obtain ⟨q,eq⟩ := ih hl (quotient a f) zs
    exact ⟨q,fun x => by rw [form,eq,vanish,evalFactor,Int.mul_assoc]⟩

-- P'(a) at a simple root is the product of the other differences.
def slope (l : List Int) (a : Int) := eval (vanish (l.erase a)) a

theorem nonzeroSlope (l : List Int) (h : l.Nodup) (a : Int) :
    slope l a ≠ 0 := by
  have aux (s : List Int) (ha : a ∉ s) : eval (vanish s) a ≠ 0 := by
    induction s with
    | nil => simp [vanish,eval]
    | cons b s ih =>
      rw [vanish,evalFactor]
      simp only [List.mem_cons,not_or] at ha
      exact Int.mul_ne_zero (by omega) (ih ha.2)
  exact aux _ (List.Nodup.not_mem_erase h)

-- With a divided-difference summand w(a)/scale at each distinct
-- node, the leading coefficient divided by scale is their sum.
theorem distinctInterpolation (l : List Int) (h : l.Nodup) (ne : l ≠ [])
    (d n : Poly) (w : Int → Int) (scale : Int) (hs : 0 < scale)
    (hd : ∀ a ∈ l, 0 < eval d a)
    (hw : ∀ a ∈ l, eval d a * (w a * slope l a) = eval n a * scale) :
    (∀ a ∈ l, eval d a * slope l a ≠ 0) ∧ 0 < scale ∧
    coeff (l.length-1) (blend w l) = (l.map w).sum ∧
    (∀ j, l.length ≤ j → coeff j (blend w l) = 0) ∧
    ∃ q, ∀ x, eval d x * eval (blend w l) x - eval n x * scale =
      eval (vanish l) x * eval q x := by
  refine ⟨fun a ha => Int.mul_ne_zero (Int.ne_of_gt (hd a ha)) (nonzeroSlope l h a),
    hs,?_,?_,?_⟩
  · have len : 0 < l.length := by cases l <;> simp_all
    rw [leadingBlend _ _ _ (by omega),if_pos (by omega)]
  · intro j hj
    rw [leadingBlend _ _ _ (by omega),if_neg (by omega)]
  · let f := plus (times d (blend w l)) (minus (times n (C scale)))
    have z (a : Int) (ha : a ∈ l) : eval f a = 0 := by
      simp only [f,eval,atNode w ha]
      change eval d a * (w a * slope l a) + -(eval n a * scale) = 0
      rw [hw a ha,Int.add_right_neg]
    obtain ⟨q,eq⟩ := factorRoots l h f z
    exact ⟨q,fun x => by simpa only [f,eval,Int.sub_eq_add_neg] using eq x⟩

#print axioms coeffFactor
#print axioms atNode
#print axioms leadingBlend
#print axioms factorRoots
#print axioms nonzeroSlope
#print axioms distinctInterpolation
end Hann.Poly
