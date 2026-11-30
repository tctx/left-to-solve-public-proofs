import RepeatedRootSupplyGap
import RepeatedUniqueSupply
import RepeatedSupplyCRT19

/-! An exact valuation-nineteen bound for a unique least charged root. -/
namespace RepeatedK19UniqueRoot
open Finset BinaryFibreFactorization LargestChildForest RepeatedPhysicalWeight UniqueFactorizationMonoid

theorem bound {d e p : ℕ} {T : Finset ℕ} (odd : Odd d)
    (G : Forest T (fibre (257^(2^19)) d) e)
    (hp : p∈factors T (fibre (257^(2^19)) d))
    (positive : 0<charge p)
    (least : ∀q∈factors T (fibre (257^(2^19)) d), charge p≤charge q)
    (unique : ∀q∈factors T (fibre (257^(2^19)) d), charge q=charge p → q=p) :
    8388609 ≤ supply T p ∧ ((¬3∣supply T p) → (¬5∣supply T p) → 159907841 ≤ supply T p) := by
  classical
  let R := factors T (fibre (257^(2^19)) d)
  have dp : 0<d := by obtain ⟨w,h⟩:=odd;omega
  have u : ¬257∣supply T p := by
    intro h
    obtain ⟨w,hw,dv⟩ := ((show Nat.Prime 257 by norm_num).prime.dvd_finsetProd_iff id).mp h
    exact (G.ordinary w (mem_filter.mp hw).1).2.2
      ((Nat.prime_dvd_prime_iff_eq (by norm_num) (G.ordinary w (mem_filter.mp hw).1).1).mp dv).symm
  have ⟨tie,digit⟩ := RepeatedUniqueSupply.digit odd dp R hp charge (supply T)
    positive least unique (fun _ h=>root_form (by decide : 1≤19) odd G h) G.root_product u
  have hb : 1<(257:ℕ)^(2^19) := Nat.one_lt_pow (by positivity) (by decide)
  obtain ⟨mem,div⟩ := mem_filter.mp hp
  have pd : p∣257^(2^19*d)+1 := by
    apply dvd_trans div
    rw [pow_mul,product_fibres hb odd]
    exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl,dp.ne'⟩)
  have root := (RepeatedNonleafRoots.root_size (G.ordinary p mem).1 (G.ordinary p mem).2.1 pd).2
  have v := RepeatedRootSupplyGap.dyadic root (root_form (by decide : 1≤19) odd G hp)
  rw [tie] at v
  have congr := (RepeatedRootSupplyGap.base_power 19 (d/radical d)).mul_right (supply T p)
  rw [one_mul] at congr
  have dyadic := congr.symm.trans v
  exact ⟨RepeatedSupplyCRT19.lower dyadic digit,RepeatedSupplyCRT19.spent_lower dyadic digit⟩
#print axioms bound
end RepeatedK19UniqueRoot
