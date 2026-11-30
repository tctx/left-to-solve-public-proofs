import RepeatedWeightedDigit
import RepeatedSingleUncharged
import RepeatedNonleafRoots

/-! A lower bound for products of actual children at the least charged root. -/
namespace RepeatedPhysicalWeight
open Finset BinaryFibreFactorization LargestChildForest
noncomputable def charge (p : ℕ) := (p+1).factorization 257
def supply (T : Finset ℕ) (p : ℕ) := ∏q∈children T p,q

theorem root_form {k d e : ℕ} {T : Finset ℕ} (hk : 1≤k) (odd : Odd d)
    (G : Forest T (fibre (257^(2^k)) d) e) {p : ℕ}
    (hp : p∈factors T (fibre (257^(2^k)) d)) : p+1=2*257^(charge p)*supply T p := by
  classical
  obtain ⟨mem,dv⟩ := mem_filter.mp hp
  have hb : 1<(257:ℕ)^(2^k) := Nat.one_lt_pow (by positivity) (by decide)
  have dp : d≠0 := by obtain ⟨w,h⟩:=odd;omega
  have src : p∣257^(2^k*d)+1 := by
    apply dvd_trans dv
    rw [pow_mul,product_fibres hb odd]
    exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl,dp⟩)
  obtain ⟨pp,p2,_⟩ := G.ordinary p mem
  have r := (RepeatedNonleafRoots.root_size pp p2 src).2.of_dvd
    (show 4∣2^(k+1) from pow_dvd_pow 2 (by omega : 2≤k+1))
  have mod4 : p%4=1 := r
  have val : (p+1).factorization 2=1 := by
    have lo : 1≤(p+1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (by omega : 2∣p+1)
    have no : ¬(2:ℕ)^2∣p+1 := by change ¬4∣p+1;omega
    have high : ¬2≤(p+1).factorization 2 := mt
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p) (k:=2)).mpr no
    omega
  simpa only [charge,supply,val,pow_one] using G.shift_product p mem

theorem floor_at_min {k d e : ℕ} {T : Finset ℕ} (hk : 1≤k) (odd : Odd d)
    (G : Forest T (fibre (257^(2^k)) d) e) {p : ℕ}
    (hp : p∈factors T (fibre (257^(2^k)) d)) (positive : 0<charge p)
    (least : ∀q∈factors T (fibre (257^(2^k)) d),charge p≤charge q) :
    128≤RepeatedWeightedDigit.weight (factors T (fibre (257^(2^k)) d)) charge (supply T) (charge p) := by
  classical
  have dp : 0<d := by obtain ⟨w,h⟩:=odd;omega
  apply RepeatedWeightedDigit.weight_floor odd dp _ _ _ positive least (fun _ h=>root_form hk odd G h) G.root_product
  unfold RepeatedWeightedDigit.weight
  apply Finset.sum_pos'
  · intro i hi
    exact ite_nonneg (Int.natCast_nonneg _) le_rfl
  · refine ⟨p,hp,?_⟩
    rw [if_pos (Eq.refl (charge p)),Int.natCast_pos]
    unfold supply
    exact Finset.prod_pos (fun q hq=>(G.ordinary q (mem_filter.mp hq).1).1.pos)
#print axioms floor_at_min

theorem only_free {k d e : ℕ} {T : Finset ℕ} (hk : 1≤k) (odd : Odd d)
    (G : Forest T (fibre (257^(2^k)) d) e) {p : ℕ}
    (hp : p∈factors T (fibre (257^(2^k)) d))
    (free : ¬257∣p+1)
    (others : ∀q∈factors T (fibre (257^(2^k)) d),q≠p → 257∣q+1) : 515 ≤ supply T p := by
  classical
  have shape := root_form hk odd G hp
  have z : charge p=0 := Nat.factorization_eq_zero_of_not_dvd free
  rw [z,pow_zero,mul_one] at shape
  apply RepeatedSingleUncharged.child_product odd _ hp G.root_product others free shape
    (G.ordinary p (mem_filter.mp hp).1).1.one_lt
  apply Finset.prod_induction _ Odd (fun _ _ hx hy=>hx.mul hy) odd_one
  intro q hq
  obtain ⟨pr,ne,_⟩ := G.ordinary q (mem_filter.mp hq).1
  exact pr.odd_of_ne_two ne
#print axioms only_free
end RepeatedPhysicalWeight
