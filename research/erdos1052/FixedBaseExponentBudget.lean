import GlobalOddExponentSuppliers
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# Simultaneous prime-power charges from an odd exponent
The quotient congruence and first-layer witnesses are due to @adammcarter.
The prime-power order construction adapts @CodeWhale44 and @physbuzz in
Erdős 1052 R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R3 and the corresponding
binary-base primitive-witness reduction R1.H2.R1.H1.R1.H3.R1.H2.R1.
-/
namespace FixedBaseExponentBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod exists_prime_mod3)

/-- Order-one witnesses are indexed by their own prime, and all other
witnesses are indexed by their exact order. -/
noncomputable def label (z p : ℕ) : ℕ := if p ∣ z+1 then p else orderOf (-(z : ZMod p))

theorem layer {z e l k : ℕ} (zmod : z%3=2) (odd : Odd e) (lp : l.Prime)
    (lm : l%3=2) (div : l^(k+1) ∣ e) (exceptional : l ∣ z+1 → k=0) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ p ∣ z^e+1 ∧ label z p = l^(k+1) := by
  obtain ⟨u, eu⟩ := div
  have oe := Nat.odd_mul.mp (eu ▸ odd)
  have ol : Odd l := (Nat.odd_mul.mp (pow_succ l k ▸ oe.1)).2
  let y := z ^ l^k
  have dz : z+1 ∣ y+1 := by simpa [y] using (ol.pow (n:=k)).nat_add_dvd_pow_add_pow z 1
  obtain ⟨Q, eqQ, conQ⟩ := exists_quot_mod (z:=y) ol
  have con : Q ≡ l [MOD y+1] := conQ
  have c3 := con.of_dvd ((show 3∣z+1 by omega).trans dz)
  obtain ⟨p, pr, pQ, pm⟩ := exists_prime_mod3 Q (Eq.trans c3 lm)
  have big : p ∣ z^(l^(k+1))+1 := by
    rw [pow_succ,pow_mul,add_comm]
    change p ∣ 1+y^l
    rw [eqQ]
    exact pQ.mul_left _
  have root : p ∣ z^e+1 := by
    apply big.trans
    simpa only [eu, pow_mul,one_pow] using oe.2.nat_add_dvd_pow_add_pow (z^l^(k+1)) 1
  have p2 : p ≠ 2 := by
    rintro rfl
    rcases Nat.even_or_odd z with even | oz
    · have d2 : 2 ∣ z := even.two_dvd
      have := (Nat.dvd_add_right (d2.trans (dvd_pow_self z (pow_ne_zero _ lp.ne_zero)))).mp big
      omega
    · have mod2 : Q%2=l%2 := con.of_dvd ((show 2∣z+1 by have := Nat.odd_iff.mp oz; omega).trans dz)
      have := Nat.odd_iff.mp ol
      have := Nat.mod_eq_zero_of_dvd pQ
      omega
  refine ⟨p,pr,p2,pm,root,?_⟩
  have eqprime (small : p∣y+1) : p=l := by
    apply (Nat.prime_dvd_prime_iff_eq pr lp).mp
    exact ((con.of_dvd small).dvd_iff dvd_rfl).mp pQ
  by_cases original : p∣z+1
  · have eq := eqprime (original.trans dz)
    subst p
    simp [label, original, exceptional original]
  · rw [label,if_neg original]
    have small : ¬p∣y+1 := by
      intro h
      obtain rfl := eqprime h
      let : Fact p.Prime := ⟨pr⟩
      have hx := (ZMod.natCast_eq_zero_iff _ _).mpr h
      change ((z^(p^k)+1 : ℕ) : ZMod p)=0 at hx
      push_cast at hx
      rw [ZMod.pow_card_pow] at hx
      exact original ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hx))
    let : Fact l.Prime := ⟨lp⟩
    apply orderOf_eq_prime_pow
    · rw [(ol.pow : Odd (l^k)).neg_pow]
      intro h
      apply small
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      change ((z^(l^k)+1 : ℕ) : ZMod p)=0
      push_cast
      linear_combination -h
    · rw [(ol.pow : Odd (l^(k+1))).neg_pow]
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr big
      push_cast at h
      linear_combination -h

/-- Any finite set of prime-power layers has this common budget. Each
prime dividing z+1 may use its first layer, and every other prime may
use all of its layers. The base component's full 3-adic charge is kept. -/
theorem simultaneous {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hz : z∈n.primeFactors) (zmod : z%3=2) (odd : Odd (n.factorization z))
    (D : Finset ℕ) (layers : ∀ d∈D, ∃ l k : ℕ, l.Prime ∧ l%3=2 ∧
      d=l^(k+1) ∧ d∣n.factorization z ∧ (l∣z+1 → k=0)) :
    D.card + (1+z^n.factorization z).factorization 3 ≤ n.factorization 3 +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ p%3=2 ∧ Even (n.factorization p))).card := by
  classical
  have witness (d : ℕ) (hd : d∈D) :
      ∃ p, p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣z^n.factorization z+1 ∧ label z p=d := by
    obtain ⟨l,k,lp,lm,rfl,div,ex⟩ := layers d hd
    exact layer zmod odd lp lm div ex
  choose! f hf using witness
  let P := D.image f
  have Pcard : P.card = D.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    exact (hf i hi).2.2.2.2.symm.trans ((congrArg (label z) eq).trans (hf j hj).2.2.2.2)
  have info (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∈n.primeFactors ∧ p≠z := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨pr,ne,md,rt,_⟩ := hf d hd
    have comp : 1+z^n.factorization z ∣ 2*n := by
      rw [←prod_eq_two_mul hu]
      exact Finset.dvd_prod_of_mem _ hz
    have total := (show f d ∣ 1+z^n.factorization z by rwa [add_comm]).trans comp
    have hn := (pr.dvd_mul.mp total).resolve_left (fun h => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    refine ⟨pr,ne,md,Nat.mem_primeFactors.mpr ⟨pr,hn,hu.2.ne'⟩,?_⟩
    intro eq
    rw [eq] at rt
    have pos := (Nat.prime_of_mem_primeFactors hz).factorization_pos_of_dvd hu.2.ne' (Nat.dvd_of_mem_primeFactors hz)
    have h := (Nat.dvd_add_right (dvd_pow_self z pos.ne')).mp rt
    exact (Nat.prime_of_mem_primeFactors hz).ne_one (Nat.dvd_one.mp h)
  let pred := fun p : ℕ => Odd (n.factorization p)
  let G := P.filter pred
  let v := fun p : ℕ => (1+p^n.factorization p).factorization 3
  have weight : G.card ≤ ∑ p∈G, v p := by
    calc
      G.card = ∑ _p∈G, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
        obtain ⟨hm,ho⟩ := Finset.mem_filter.mp hp
        have md := (info p hm).2.2.1
        apply Nat.prime_three.factorization_pos_of_dvd (by omega)
        apply (show 3∣p+1 by omega).trans
        simpa only [one_pow,Nat.add_comm 1] using (show Odd (n.factorization p) from ho).nat_add_dvd_pow_add_pow p 1
  have absent : z∉G := by
    intro h
    exact (info z (Finset.mem_filter.mp h).1).2.2.2.2 rfl
  have sub : insert z G ⊆ n.primeFactors := by
    intro p h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact hz
    · exact (info p (Finset.mem_filter.mp h).1).2.2.2.1
  have total : ∑ p∈n.primeFactors, v p = n.factorization 3 := by
    have h := congrArg (fun m : ℕ => m.factorization 3) (prod_eq_two_mul hu)
    rw [Nat.factorization_prod_apply (fun p _ => by omega), Nat.factorization_mul (by decide) hu.2.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] at h
    exact h
  have paid : G.card + v z ≤ n.factorization 3 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=v) sub (by simp)
    rw [Finset.sum_insert absent,total] at h
    omega
  have bad : (P.filter (fun p => ¬pred p)).card ≤
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ p%3=2 ∧ Even (n.factorization p))).card := by
    apply Finset.card_le_card
    intro p h
    obtain ⟨hm,no⟩ := Finset.mem_filter.mp h
    obtain ⟨_,ne,md,mem,_⟩ := info p hm
    exact Finset.mem_filter.mpr ⟨mem,ne,md,(Nat.even_or_odd _).resolve_right no⟩
  have split := P.card_filter_add_card_filter_not pred
  change (P.filter pred).card + (1+z^n.factorization z).factorization 3 ≤ n.factorization 3 at paid
  omega

/-- Exact value of the reserved base charge by LTE. -/
theorem base_charge {z e : ℕ} (zmod : z%3=2) (odd : Odd e) :
    (1+z^e).factorization 3 = (z+1).factorization 3 + e.factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (p:=3) (x:=z) (y:=1)
    (by decide) (by omega) (by omega) odd
  simpa only [Nat.factorization_def _ Nat.prime_three, one_pow, Nat.add_comm 1] using h

#print axioms base_charge
#print axioms layer
#print axioms simultaneous
end FixedBaseExponentBudget
