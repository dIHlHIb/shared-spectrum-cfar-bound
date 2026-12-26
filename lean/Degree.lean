-- Copyright (c) 2026 dIHlHIb. MIT.
import Polynomial

namespace Hann

-- Degree strictly below n. At n=0 only the zero function is allowed.
-- At every other level division of f(X)-f(a) by X-a loses one degree.
def Below : Nat → (Int → Int) → Prop
  | 0, f => ∀ x, f x = 0
  | n+1, f => ∀ a : Int, ∃ q : Int → Int, Below n q ∧
      ∀ x : Int, f x = f a + (x-a)*q x

namespace Below
variable {f g : Int → Int} {n : Nat}

theorem zero (n : Nat) : Below n (fun _ => 0) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun _ => ⟨_,ih,by simp⟩

theorem constant (a : Int) : Below 1 (fun _ => a) :=
  fun _ => ⟨_,zero 0,by simp⟩

theorem plus (hf : Below n f) (hg : Below n g) : Below n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero =>
    rw [Below] at hf hg ⊢
    simp [hf,hg]
  | succ n ih =>
    intro a
    obtain ⟨u,hu,eu⟩ := hf a
    obtain ⟨v,hv,ev⟩ := hg a
    refine ⟨_,ih hu hv,?_⟩
    intro x
    dsimp only
    rw [Int.mul_add]
    have := eu x
    have := ev x
    omega

theorem scale (c : Int) (hf : Below n f) : Below n (fun x => c * f x) := by
  induction n generalizing f with
  | zero =>
    rw [Below] at hf ⊢
    simp [hf]
  | succ n ih =>
    intro a
    obtain ⟨u,hu,eu⟩ := hf a
    refine ⟨_,ih hu,?_⟩
    intro x
    dsimp only
    rw [eu x,Int.mul_add,Int.mul_left_comm c (x-a)]

theorem weaken (hf : Below n f) : Below (n+1) f := by
  induction n generalizing f with
  | zero =>
    rw [Below] at hf
    exact fun a => ⟨_,zero 0,by simp [hf]⟩
  | succ n ih =>
    intro a
    obtain ⟨u,h,eq⟩ := hf a
    exact ⟨u,ih h,eq⟩

theorem linear (b : Int) (hf : Below n f) : Below (n+1) (fun x => (x+b)*f x) := by
  cases n with
  | zero =>
    rw [Below] at hf
    simpa only [hf,Int.mul_zero] using zero 1
  | succ n =>
    intro a
    obtain ⟨u,hu,eu⟩ := hf a
    refine ⟨_,plus hf (weaken (scale (a+b) hu)),?_⟩
    intro x
    dsimp only
    have e := congrArg (fun z => (a+b)*z) (eu x)
    dsimp only at e
    rw [Int.mul_add,Int.mul_left_comm (a+b) (x-a)] at e
    rw [Int.mul_add,Int.sub_mul]
    rw [Int.add_mul] at e ⊢
    rw [Int.add_mul a b (f a)] at e ⊢
    omega

theorem power (n : Nat) : Below (n+1) (fun x => x^n) := by
  induction n with
  | zero => simpa using constant 1
  | succ n ih =>
    simpa only [Int.add_zero,Int.pow_succ,Int.mul_comm] using linear 0 ih

-- Uniqueness at distinct integer nodes a_i = -s v_i.
theorem roots (l : List Int) (nd : l.Nodup) (s : Int) (ne : s ≠ 0)
    (hf : Below l.length f) (z : ∀ a ∈ l, f (-s*a) = 0) : ∀ x, f x = 0 := by
  induction l generalizing f with
  | nil => exact hf
  | cons a l ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨q,hq,eq⟩ := hf (-s*a)
    have form (x : Int) : f x = (x - -s*a)*q x := by
      rw [eq x,z _ (by simp),Int.zero_add]
    have vanish (b : Int) (hb : b ∈ l) : q (-s*b) = 0 := by
      have e := form (-s*b)
      rw [z _ (by simp [hb])] at e
      apply (Int.mul_eq_zero.mp e.symm).resolve_left
      intro h
      have k := Int.eq_of_mul_eq_mul_left (a := -s) (by omega)
        (show -s*b = -s*a by omega)
      exact no (k ▸ hb)
    intro x
    rw [form,ih tail hq vanish,Int.mul_zero]

theorem unique (l : List Int) (nd : l.Nodup) (s : Int) (ne : s ≠ 0)
    (hf : Below l.length f) (hg : Below l.length g)
    (agree : ∀ a ∈ l, f (-s*a) = g (-s*a)) : ∀ x, f x = g x := by
  have h := roots l nd s ne (plus hf (scale (-1) hg)) (by
    intro a ha
    rw [agree a ha]
    omega)
  intro x
  have := h x
  omega

#print axioms linear
#print axioms roots
#print axioms unique
end Below
end Hann
