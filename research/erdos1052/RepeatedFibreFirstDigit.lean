import ActualRadicalCyclotomicEnvelope

/-! The first nonconstant residue of an actual odd-label cyclotomic factor. -/
namespace RepeatedFibreFirstDigit
open Finset BinaryFibreFactorization ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem product_linear {A ι : Type*} [CommRing A] (S : Finset ι)
    (f : ι→A) (x : A) (square : x^2=0) :
    (∏i∈S, (1+f i*x))=1+(∑i∈S, f i)*x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha,sum_insert ha,ih]
    linear_combination (f a*(∑i∈S,f i))*square

theorem linear {A : Type*} [CommRing A] {b : ℕ} (hb : 1<b)
    (square : (b:A)^2=0) {d : ℕ} (odd : Odd d) :
    (fibre b d:A)=1+(moebius d:A)*(b:A) := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d=1
    · subst d; simp [fibre_one hb,add_comm]
    have positive : 0<d := by obtain ⟨z,h⟩ := odd; omega
    let g := fun t : ℕ => (1+(moebius t:A)*(b:A))
    have sum0 : (∑t∈d.divisors,moebius t)=0 := by
      rw [←coe_zeta_mul_apply,coe_zeta_mul_moebius,one_apply_ne one]
    have sg : (∑t∈d.divisors,(moebius t:A))=0 := by
      simpa only [Int.cast_sum,Int.cast_zero] using congrArg (Int.cast (R:=A)) sum0
    have fullG : (∏t∈d.divisors,g t)=1 := by
      dsimp [g]; rw [product_linear _ _ _ square,sg]; ring
    have power : (b:A)^d=0 := by
      obtain ⟨r,hr⟩ : ∃r,d=2+r := ⟨d-2,by omega⟩
      rw [hr,pow_add,square,zero_mul]
    have fullF : (∏t∈d.divisors,(fibre b t:A))=1 := by
      have cast := congrArg (Nat.cast (R:=A)) (product_fibres hb odd)
      push_cast at cast
      simpa only [power,zero_add] using cast.symm
    have self : d∈d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,positive.ne'⟩
    let S := d.divisors.erase d
    have pr : (∏t∈S,(fibre b t:A))=∏t∈S,g t := by
      apply prod_congr rfl
      intro t ht
      obtain ⟨ne,mem⟩ := mem_erase.mp ht
      have dv := Nat.dvd_of_mem_divisors mem
      exact ih t (lt_of_le_of_ne (Nat.le_of_dvd positive dv) ne) (Odd.of_dvd_nat odd dv)
    have e1 : (∏t∈S,g t)*(fibre b d:A)=1 := by
      rw [←pr]; exact (prod_erase_mul _ _ self).trans fullF
    have e2 : (∏t∈S,g t)*g d=1 := (prod_erase_mul _ _ self).trans fullG
    calc
      (fibre b d:A) = (fibre b d:A)*1 := (mul_one _).symm
      _ = (fibre b d:A)*((∏t∈S,g t)*g d) := by rw [e2]
      _ = ((∏t∈S,g t)*(fibre b d:A))*g d := by ring
      _ = g d := by rw [e1,one_mul]

#print axioms linear
end RepeatedFibreFirstDigit
