import RepeatedPhysicalWeight
import Mathlib.FieldTheory.Finite.Basic

/-! A least-charge stratum forces a large product of immediate ordinary children. -/
namespace RepeatedRootSupplyGap
open Finset BinaryFibreFactorization LargestChildForest RepeatedPhysicalWeight UniqueFactorizationMonoid

theorem dyadic {k s U p : ℕ} (res : p≡1 [MOD 2^(k+1)]) (form : p+1=2*257^s*U) :
    257^s*U≡1 [MOD 2^k] := by
  apply Nat.ModEq.mul_left_cancel' (c:=2) (by decide)
  have h := res.add_right 1
  rw [form,pow_succ] at h
  simpa only [Nat.mul_comm (2^k) 2,Nat.mul_assoc] using h

theorem base_power (k t : ℕ) : 257^(2^k*t)≡1 [MOD 2^k] := by
  have cop : Nat.Coprime 257 (2^(k+1)) := (show Nat.Coprime 257 2 by decide).pow_right _
  have h := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime_pow_succ Nat.prime_two] at h
  simp only [Nat.reduceSub,mul_one] at h
  simpa only [pow_mul,one_pow] using (h.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))).pow t

private theorem bounded_eq {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (aa : a ≤ m) (bb : b ≤ m)
    (eq : a≡b [MOD m]) : a=b :=
  le_antisymm (eq.le_of_lt_add (by omega)) (eq.symm.le_of_lt_add (by omega))

theorem exists_large {k d e : ℕ} {T : Finset ℕ} (hk : 1≤k) (odd : Odd d)
    (G : Forest T (fibre (257^(2^k)) d) e) :
    ∃p∈factors T (fibre (257^(2^k)) d),2^k < supply T p := by
  classical
  let b := (257:ℕ)^(2^k)
  let R := factors T (fibre b d)
  have hb : 1<b := Nat.one_lt_pow (by positivity) (by decide)
  have dp : 0<d := by obtain ⟨w,h⟩:=odd;omega
  have nonempty : R.Nonempty := by
    by_contra! no
    have root := G.root_product
    change fibre b d=∏p∈R,p at root
    rw [no,prod_empty] at root
    have := one_lt_fibre hb dp
    omega
  obtain ⟨p,hp,least⟩ := R.exists_min_image charge nonempty
  have congruence (q) (hq:q∈R) : 2^(k+1)<q ∧ q≡1 [MOD 2^(k+1)] := by
    obtain ⟨mem,dv⟩ := mem_filter.mp hq
    apply RepeatedNonleafRoots.root_size (G.ordinary q mem).1 (G.ordinary q mem).2.1
    apply dvd_trans dv
    rw [pow_mul,product_fibres hb odd]
    exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl,dp.ne'⟩)
  have pos (q : ℕ) : 0 < supply T q :=
    Finset.prod_pos (fun w h=>(G.ordinary w (mem_filter.mp h).1).1.pos)
  have residue (q) (hq:q∈R) := dyadic (congruence q hq).2 (root_form hk odd G hq)
  change ∃q∈R,2^k < supply T q
  by_contra! small
  have shape := root_form hk odd G hp
  have positive : 0<charge p := by
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,pow_zero,mul_one] at shape
    have big := (congruence p hp).1
    have sm := small p hp
    rw [pow_succ] at big
    omega
  have uniq {q : ℕ} (hq:q∈R) (same : charge q=charge p) : q=p := by
    have v := residue q hq
    rw [same] at v
    have cop : Nat.Coprime (2^k) (257^charge p) :=
      ((show Nat.Coprime 2 257 by decide).pow_left _).pow_right _
    have us := bounded_eq (pos q) (pos p) (small q hq) (small p hp)
      (Nat.ModEq.cancel_left_of_coprime cop (v.trans (residue p hp).symm))
    have qs := root_form hk odd G hq
    rw [same,us] at qs
    omega
  have weight : RepeatedWeightedDigit.weight R charge (supply T) (charge p)=(supply T p:ℤ) := by
    unfold RepeatedWeightedDigit.weight
    rw [sum_eq_single p]
    · simp
    · intro q hq ne
      exact if_neg (fun h=>ne (uniq hq h))
    · exact fun h=>False.elim (h hp)
  have cases := RepeatedWeightedDigit.residue_classes odd dp R charge (supply T)
    positive least (fun _ h=>root_form hk odd G h) G.root_product
  dsimp only at cases
  rw [weight] at cases
  have unit : ¬257∣supply T p := by
    intro h
    obtain ⟨w,hw,dv⟩ := ((show Nat.Prime 257 by norm_num).prime.dvd_finsetProd_iff id).mp h
    exact (G.ordinary w (mem_filter.mp hw).1).2.2
      ((Nat.prime_dvd_prime_iff_eq (by norm_num) (G.ordinary w (mem_filter.mp hw).1).1).mp dv).symm
  have tie : charge p=2^k*(d/radical d) := by
    rcases cases with early|same|same
    · exfalso
      apply unit
      exact_mod_cast (Int.dvd_of_emod_eq_zero early.2)
    · exact same.1
    · exact same.1
  have v := residue p hp
  rw [tie] at v
  have first := (base_power k (d/radical d)).mul_right (supply T p)
  rw [one_mul] at first
  have one := bounded_eq (pos p) (by decide : 0<1) (small p hp) (show 1≤(2:ℕ)^k from Nat.one_le_iff_ne_zero.mpr (by positivity)) (first.symm.trans v)
  have bound := floor_at_min hk odd G hp positive least
  change 128≤RepeatedWeightedDigit.weight R charge (supply T) (charge p) at bound
  rw [weight,one] at bound
  norm_num at bound
#print axioms exists_large
end RepeatedRootSupplyGap
