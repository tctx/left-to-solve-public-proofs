import RepeatedFermatRoot
import RepeatedRootSupplyGap

namespace RepeatedDoubleSupply
open Finset BinaryFibreFactorization LargestChildForest RepeatedPhysicalWeight UniqueFactorizationMonoid
private theorem bounded_eq {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (aa : a ≤ m) (bb : b ≤ m)
    (eq : a≡b [MOD m]) : a=b :=
  le_antisymm (eq.le_of_lt_add (by omega)) (eq.symm.le_of_lt_add (by omega))

theorem double {k d e : ℕ} {T : Finset ℕ} (hk8 : 8≤k) (odd : Odd d)
    (G : Forest T (fibre (257^(2^k)) d) e) :
    ∃p∈factors T (fibre (257^(2^k)) d),2^(k+1) < supply T p := by
  classical
  have hk : 1≤k := by omega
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
  have src (q) (hq:q∈R) : q∣257^(2^k*d)+1 := by
    apply dvd_trans (mem_filter.mp hq).2
    rw [pow_mul,product_fibres hb odd]
    exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl,dp.ne'⟩)
  have pos (q : ℕ) : 0 < supply T q :=
    Finset.prod_pos (fun w h=>(G.ordinary w (mem_filter.mp h).1).1.pos)
  change ∃q∈R,2^(k+1) < supply T q
  by_contra! small
  have shape := root_form hk odd G hp
  have charged (q) (hq:q∈R) : 0<charge q := by
    obtain ⟨pp,p2,_⟩ := G.ordinary q (mem_filter.mp hq).1
    have r := RepeatedNonleafRoots.root_size pp p2 (src q hq)
    have exc := RepeatedFermatRoot.skip hk8 pp p2 (src q hq)
    have Mpos : 1<(2:ℕ)^(k+1) := Nat.one_lt_pow (by omega) (by decide)
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : 1≤q)).mp r.2.symm
    have t2 : 2≤t := by
      by_contra! low
      have t0 : t=0 ∨ t=1 := by omega
      rcases t0 with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at ht <;> omega
    have lower := Nat.mul_le_mul_left (2^(k+1)) t2
    have sm := small q hq
    have form := root_form hk odd G hq
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,pow_zero,mul_one] at form
    omega
  have positive := charged p hp
  have residue (q) (hq:q∈R) := RepeatedRootSupplyGap.dyadic (k:=k+1)
    (RepeatedChargedQuadratic.stronger (G.ordinary q (mem_filter.mp hq).1).1
      (G.ordinary q (mem_filter.mp hq).1).2.1
      (((show Nat.Prime 257 by norm_num).dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mpr (charged q hq))
      (src q hq)) (root_form hk odd G hq)
  have uniq {q : ℕ} (hq:q∈R) (same : charge q=charge p) : q=p := by
    have v := residue q hq
    rw [same] at v
    have cop : Nat.Coprime (2^(k+1)) (257^charge p) :=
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
  have power := Nat.ModEq.pow_totient ((show Nat.Coprime 257 2 by decide).pow_right (k+1))
  rw [Nat.totient_prime_pow_succ Nat.prime_two] at power
  simp only [Nat.reduceSub,mul_one] at power
  have power2 := power.pow (d/radical d)
  rw [←pow_mul,one_pow] at power2
  have first := power2.mul_right (supply T p)
  rw [one_mul] at first
  have one := bounded_eq (pos p) (by decide : 0<1) (small p hp) (show 1≤(2:ℕ)^(k+1) from Nat.one_le_iff_ne_zero.mpr (by positivity)) (first.symm.trans v)
  have bound := floor_at_min hk odd G hp positive least
  change 128≤RepeatedWeightedDigit.weight R charge (supply T) (charge p) at bound
  rw [weight,one] at bound
  norm_num at bound
#print axioms double
end RepeatedDoubleSupply
