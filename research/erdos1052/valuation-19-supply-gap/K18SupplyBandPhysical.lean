import K18SupplyBandSound

/-! Every valuation-at-least-eighteen repeated nonbase fibre in the present-1783 branch has
a root whose ordinary child product exceeds the entire shallow cutoff. -/
namespace K18SupplyBand
open Finset BinaryFibreFactorization LargestChildForest RepeatedPhysicalWeight UniqueFactorizationMonoid

theorem large {P T : Finset ℕ} {a e d c k : ℕ} (hk : 18≤k) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠257)
    (bal : (2^a+1)*(1+257^e)*(∏q∈P,(q+1))=2^(a+1)*257^e*(∏q∈P,q))
    (mandatory : H3Floor.core⊆P) (sub : T⊆P) (odd : Odd d)
    (G : Forest T (fibre (257^(2^k)) d) c) :
    ∃p∈factors T (fibre (257^(2^k)) d), 10^13 < supply T p := by
  classical
  let R := factors T (fibre (257^(2^k)) d)
  have divM : M∣2^k := pow_dvd_pow 2 hk
  let U := supply T
  have dp : 0<d := by obtain ⟨w,h⟩:=odd;omega
  have hb : 1<(257:ℕ)^(2^k) := Nat.one_lt_pow (by positivity) (by decide)
  have nonempty : R.Nonempty := by
    by_contra! no
    have root := G.root_product
    change fibre (257^(2^k)) d=∏q∈R,q at root
    rw [no,prod_empty] at root
    have := one_lt_fibre hb dp
    omega
  have form (p) (hp:p∈R) : p+1=2*257^(charge p)*U p := root_form (by omega : 1≤k) odd G hp
  have residue (p) (hp:p∈R) : 257^(charge p)*U p≡1 [MOD M] := by
    obtain ⟨mem,dv⟩ := mem_filter.mp hp
    have pd : p∣257^(2^k*d)+1 := by
      apply dvd_trans dv
      rw [pow_mul,product_fibres hb odd]
      exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl,dp.ne'⟩)
    exact (RepeatedRootSupplyGap.dyadic (RepeatedNonleafRoots.root_size
      (G.ordinary p mem).1 (G.ordinary p mem).2.1 pd).2 (form p hp)).of_dvd divM
  change ∃p∈R,H < U p
  by_contra! small
  have permittedRoot (q) (hq:q∈R) : U q∈allowed := by
    have reduced := (residue q hq).of_dvd (by decide : 256∣M)
    have lhs := ((by decide : 257≡1 [MOD 256]).pow (charge q)).mul_right (U q)
    rw [one_pow,one_mul] at lhs
    exact small_mem pr bal mandatory sub (small q hq) (lhs.symm.trans reduced)
  obtain ⟨p,hp,least⟩ := R.exists_min_image charge nonempty
  have cp : 0<charge p := by
    by_contra! zero
    have z : charge p=0 := Nat.eq_zero_of_le_zero zero
    have x := residue p hp
    rw [z,pow_zero,one_mul] at x
    have one := one_of_class (permittedRoot p hp) x
    have shape := form p hp
    have prime := (G.ordinary p (mem_filter.mp hp).1).1.two_le
    rw [z,pow_zero,mul_one,one,mul_one] at shape
    omega
  let L := R.filter (fun q=>charge q=charge p)
  let C := L.image U
  have inject : Set.InjOn U (L : Set ℕ) := by
    intro q hq w hw eq
    obtain ⟨qr,qe⟩ := mem_filter.mp hq
    obtain ⟨wr,we⟩ := mem_filter.mp hw
    have v := form q qr
    have z := form w wr
    rw [qe,eq] at v
    rw [we] at z
    omega
  have wt : RepeatedWeightedDigit.weight R charge U (charge p)=((∑v∈C,v:ℕ):ℤ) := by
    change _=((∑v∈L.image U,v : ℕ):ℤ)
    rw [sum_image inject, Nat.cast_sum]
    simp only [L,sum_filter,RepeatedWeightedDigit.weight]
  have same {q} (hq:q∈L) : U q≡U p [MOD M] := by
    obtain ⟨qr,qe⟩ := mem_filter.mp hq
    have v := residue q qr
    rw [qe] at v
    have cop : Nat.Coprime M (257^(charge p)) := (show Nat.Coprime M 257 by decide).pow_right _
    exact Nat.ModEq.cancel_left_of_coprime cop (v.trans (residue p hp).symm)
  have pl : p∈L := mem_filter.mpr ⟨hp,rfl⟩
  have pc : U p∈C := mem_image_of_mem U pl
  have digits := RepeatedWeightedDigit.residue_classes odd dp R charge U cp least form G.root_product
  dsimp only at digits
  rw [wt] at digits
  have tied (eq : charge p=2^k*(d/radical d)) : (∑v∈C,v)=1 := by
    have h := residue p hp
    rw [eq] at h
    have hh := ((RepeatedRootSupplyGap.base_power k (d/radical d)).of_dvd divM).mul_right (U p)
    rw [one_mul] at hh
    have up : U p≡1 [MOD M] := hh.symm.trans h
    have un : C={1} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨(one_of_class (permittedRoot p hp) up) ▸ pc,?_⟩
      intro v hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      exact one_of_class (permittedRoot q (mem_filter.mp hq).1) ((same hq).trans up)
    simp [un]
  rcases digits with early|plus|minus
  · have nonzero := no_zero (permittedRoot p hp) C (fun v hv=>by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      exact ⟨permittedRoot q (mem_filter.mp hq).1,same hq⟩) (by
        apply Finset.sum_pos'
        · exact fun _ _=>Nat.zero_le _
        · refine ⟨U p,pc,?_⟩
          exact Finset.prod_pos fun q hq=>(G.ordinary q (mem_filter.mp hq).1).1.pos)
    exact nonzero (by exact_mod_cast early.2)
  · have z := plus.2.1
    rw [tied plus.1] at z
    norm_num at z
  · have z := minus.2.1
    rw [tied minus.1] at z
    norm_num at z
#print axioms large
end K18SupplyBand
