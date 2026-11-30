import BinaryEvenRadicalFork
import SingleLeaf255Rigidity
import Mathlib.Algebra.Polynomial.Taylor

/-! Cyclotomic slope at minus one. -/
namespace CyclotomicReciprocalSlope
open Finset Polynomial

private def val (f : ℤ[X]) := f.eval (-1)
private noncomputable def slope (f : ℤ[X]) := f.derivative.eval (-1)
private def Balanced (f : ℤ[X]) (n : ℕ) := 2*slope f= -(n:ℤ)*val f

private theorem prod_bal {ι : Type*} (S : Finset ι) (f : ι→ℤ[X]) (n : ι→ℕ)
    (each : ∀i∈S,Balanced (f i) (n i)) : Balanced (∏i∈S,f i) (∑i∈S,n i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Balanced,slope,val]
  | insert i S hi ih =>
    have a := each i (mem_insert_self _ _)
    have old := ih (fun j hj => each j (mem_insert_of_mem hj))
    simp only [Balanced,slope,val] at a old ⊢
    rw [prod_insert hi,sum_insert hi,derivative_mul,eval_add,eval_mul,eval_mul,eval_mul,Nat.cast_add]
    linear_combination ((∏j∈S,f j).eval (-1))*a + ((f i).eval (-1))*old

private theorem factor_bal {f g : ℤ[X]} {a b : ℕ} (nonzero : val f≠0)
    (left : Balanced f a) (full : Balanced (f*g) (a+b)) : Balanced g b := by
  simp only [Balanced,slope,val,derivative_mul,eval_mul,eval_add,Nat.cast_add] at *
  have prod : (f.eval (-1))*(2*g.derivative.eval (-1)+(b:ℤ)*g.eval (-1))=0 := by
    linear_combination full - g.eval (-1)*left
  have h := (mul_eq_zero.mp prod).resolve_left nonzero
  linear_combination h

private theorem odd_full {n : ℕ} (odd : Odd n) : Balanced (X^n-1) n := by
  have sign := odd.neg_one_pow (α:=ℤ)
  obtain ⟨k,h⟩ := odd
  have even : Even (n-1) := ⟨k,by omega⟩
  simp only [Balanced,slope,val,derivative_sub,derivative_X_pow,derivative_one,sub_zero,
    eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one,even.neg_one_pow,sign]
  ring

private theorem even_full {n : ℕ} (even : Even n) (positive : 0<n) (h : ℤ[X])
    (eq : h*(X+1)=X^n-1) : Balanced h (n-1) := by
  have odd : Odd (n-1) := by obtain ⟨k,hk⟩:=even;exact ⟨k-1,by omega⟩
  have pre : Even (n-1-1) := by obtain ⟨k,hk⟩:=even;exact ⟨k-1,by omega⟩
  have first := congrArg (fun f : ℤ[X]=>f.derivative.eval (-1)) eq
  simp only [derivative_mul,derivative_add,derivative_sub,derivative_X_pow,derivative_X,
    derivative_one,eval_add,eval_sub,eval_one,eval_X,eval_mul,eval_pow,eval_C,eval_zero,
    add_zero,sub_zero,neg_add_cancel,mul_zero,zero_add,mul_one,odd.neg_one_pow] at first
  have second := congrArg (fun f : ℤ[X]=>f.derivative.derivative.eval (-1)) eq
  simp only [derivative_mul,derivative_add,derivative_sub,derivative_X_pow,derivative_X,
    derivative_C,derivative_one,derivative_zero,eval_add,eval_sub,eval_one,eval_X,
    eval_mul,eval_pow,eval_C,eval_zero,add_zero,sub_zero,neg_add_cancel,mul_zero,
    zero_mul,zero_add,mul_one,odd.neg_one_pow,pre.neg_one_pow] at second
  dsimp only [Balanced,slope,val]
  linear_combination second + (↑(n-1):ℤ)*first

theorem identity {n : ℕ} (nonzero : 0<n) (notTwo : n≠2) :
    2*(cyclotomic n ℤ).derivative.eval (-1)= -(n.totient:ℤ)*(cyclotomic n ℤ).eval (-1) := by
  change Balanced (cyclotomic n ℤ) n.totient
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    by_cases n1 : n=1
    · subst n;norm_num [Balanced,slope,val,cyclotomic_one]
    let S := n.divisors.erase 2
    let U := S.erase n
    let f := fun i=>cyclotomic i ℤ
    have self : n∈S := mem_erase.mpr ⟨notTwo,Nat.mem_divisors.mpr ⟨dvd_rfl,nonzero.ne'⟩⟩
    have child {i : ℕ} (hi : i∈U) : 0 < i ∧ i < n ∧ i ≠ 2 := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      obtain ⟨no2,dm⟩ := mem_erase.mp mem
      exact ⟨Nat.pos_of_mem_divisors dm,lt_of_le_of_ne (Nat.le_of_dvd nonzero (Nat.dvd_of_mem_divisors dm)) ne,no2⟩
    have old := prod_bal U f Nat.totient (fun i hi=>ih i (child hi).2.1 (child hi).1 (child hi).2.2)
    have unit : val (∏i∈U,f i)≠0 := by
      rw [val,eval_prod]
      apply prod_ne_zero_iff.mpr
      intro i hi
      by_cases one : i=1
      · rw [one];norm_num [f,cyclotomic_one]
      · have large : 2 < i := by have := child hi;omega
        exact (cyclotomic_pos large (-1:ℤ)).ne'
    have full : Balanced (∏i∈S,f i) (∑i∈S,i.totient) := by
      by_cases two : 2∈n.divisors
      · have even : Even n := even_iff_two_dvd.mpr (Nat.dvd_of_mem_divisors two)
        have e1 := Finset.prod_erase_mul _ f two
        have e2 := Finset.sum_erase_add _ (fun i:ℕ=>i.totient) two
        change (∏i∈S,f i)*cyclotomic 2 ℤ=∏i∈n.divisors,cyclotomic i ℤ at e1
        rw [cyclotomic_two,prod_cyclotomic_eq_X_pow_sub_one nonzero] at e1
        change (∑i∈S,i.totient)+Nat.totient 2= ∑i∈n.divisors,i.totient at e2
        rw [Nat.sum_totient,Nat.totient_prime Nat.prime_two] at e2
        rw [show (∑i∈S,i.totient)=n-1 by omega]
        exact even_full even nonzero _ e1
      · have odd : Odd n := Nat.not_even_iff_odd.mp (fun ev=>two
          (Nat.mem_divisors.mpr ⟨even_iff_two_dvd.mp ev,nonzero.ne'⟩))
        change Balanced (∏i∈n.divisors.erase 2,cyclotomic i ℤ) (∑i∈n.divisors.erase 2,i.totient)
        rw [erase_eq_of_notMem two,prod_cyclotomic_eq_X_pow_sub_one nonzero,Nat.sum_totient]
        exact odd_full odd
    apply factor_bal unit old
    change Balanced ((∏i∈S.erase n,f i)*f n) ((∑i∈S.erase n,i.totient)+n.totient)
    rw [prod_erase_mul _ _ self,sum_erase_add _ _ self]
    exact full

#print axioms identity
end CyclotomicReciprocalSlope
