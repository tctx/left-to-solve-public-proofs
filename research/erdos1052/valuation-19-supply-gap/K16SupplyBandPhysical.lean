import K17SupplyBandSound
import RepeatedChargedQuadratic
import K16FreeSupply

/-! Every valuation-at-least-sixteen repeated nonbase fibre in the present-1783 branch has
a root whose ordinary child product exceeds the entire shallow cutoff. -/
namespace K17SupplyBand
open Finset BinaryFibreFactorization LargestChildForest RepeatedPhysicalWeight UniqueFactorizationMonoid

theorem large16 {P T : Finset ℕ} {a e d c k : ℕ} (hk : 16≤k) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠257)
    (bal : (2^a+1)*(1+257^e)*(∏q∈P,(q+1))=2^(a+1)*257^e*(∏q∈P,q))
    (mandatory : H3Floor.core⊆P) (sub : T⊆P) (odd : Odd d)
    (G : Forest T (fibre (257^(2^k)) d) c) :
    ∃p∈factors T (fibre (257^(2^k)) d), 10^13 < supply T p := by
  classical
  let R := factors T (fibre (257^(2^k)) d)
  have divM : M∣2^(k+1) := pow_dvd_pow 2 (by omega : 17≤k+1)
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
  have src (p) (hp:p∈R) : p∣257^(2^k*d)+1 := by
    apply dvd_trans (mem_filter.mp hp).2
    rw [pow_mul,product_fibres hb odd]
    exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl,dp.ne'⟩)
  have weak (p) (hp:p∈R) := RepeatedRootSupplyGap.dyadic (RepeatedNonleafRoots.root_size
    (G.ordinary p (mem_filter.mp hp).1).1 (G.ordinary p (mem_filter.mp hp).1).2.1 (src p hp)).2 (form p hp)
  change ∃p∈R,K18SupplyBand.H < U p
  by_contra! small
  have permittedRoot (q) (hq:q∈R) : U q∈allowed := by
    have red := (weak q hq).of_dvd (show 256∣2^k from pow_dvd_pow 2 (by omega : 8≤k))
    have lhs := ((by decide : 257≡1 [MOD 256]).pow (charge q)).mul_right (U q)
    rw [one_pow,one_mul] at lhs
    exact K18SupplyBand.small_mem pr bal mandatory sub (small q hq) (lhs.symm.trans red)
  have positive (p) (hp:p∈R) : 0<charge p := by
    by_contra! zero
    have z : charge p=0 := Nat.eq_zero_of_le_zero zero
    have w := (weak p hp).of_dvd (show 65536∣2^k from pow_dvd_pow 2 hk)
    rw [z,pow_zero,one_mul] at w
    have shape := form p hp
    rw [z,pow_zero,mul_one] at shape
    have div : 2*U p-1=p := by omega
    have sz := (RepeatedNonleafRoots.root_size
      (G.ordinary p (mem_filter.mp hp).1).1 (G.ordinary p (mem_filter.mp hp).1).2.1 (src p hp)).1
    have bnd := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 8≤k+1 by omega)
    have big : 113<p := by norm_num at bnd; omega
    have test := List.all_eq_true.mp K16FreeSupply.checked _ (permittedRoot p hp)
    have wm : U p%65536=1 := w
    simp only [K16FreeSupply.test,wm,bne_self_eq_false,Bool.false_or,
      Bool.or_eq_true,beq_iff_eq,List.any_eq_true,div] at test
    rcases test with one|⟨v,hv,eq⟩
    · omega
    · have vd : v∣p := Nat.dvd_of_mod_eq_zero (by simpa using eq)
      have alt := (Nat.dvd_prime (G.ordinary p (mem_filter.mp hp).1).1).mp vd
      simp at hv
      omega
  have residue (p) (hp:p∈R) : 257^(charge p)*U p≡1 [MOD M] := by
    have dv := ((show Nat.Prime 257 by norm_num).dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mpr (positive p hp)
    exact (RepeatedRootSupplyGap.dyadic (k:=k+1) (RepeatedChargedQuadratic.stronger
      (G.ordinary p (mem_filter.mp hp).1).1 (G.ordinary p (mem_filter.mp hp).1).2.1 dv (src p hp)) (form p hp)).of_dvd divM
  obtain ⟨p,hp,least⟩ := R.exists_min_image charge nonempty
  have cp := positive p hp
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
  have copC : (C : Set ℕ).Pairwise Nat.Coprime := by
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact coprime_supply G (mem_filter.mp (mem_filter.mp hi).1).1
      (mem_filter.mp (mem_filter.mp hj).1).1 (fun eq=>ne (congrArg U eq))
  have tied (eq : charge p=2^k*(d/radical d)) :
      (∑v∈C,v)%257≠128 ∧ (∑v∈C,v)%257≠129 := by
    have h := residue p hp
    rw [eq] at h
    have cop : Nat.Coprime 257 (2^(k+1)) := (show Nat.Coprime 257 2 by decide).pow_right _
    have step := Nat.ModEq.pow_totient cop
    rw [Nat.totient_prime_pow_succ Nat.prime_two] at step
    simp only [Nat.reduceSub,mul_one] at step
    have power := ((step.of_dvd divM).pow (d/radical d))
    rw [←pow_mul,one_pow] at power
    have hh := power.mul_right (U p)
    rw [one_mul] at hh
    have up : U p≡1 [MOD M] := hh.symm.trans h
    apply no_tie C _ copC
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    exact ⟨permittedRoot q (mem_filter.mp hq).1,(same hq).trans up⟩
  rcases digits with early|plus|minus
  · have nonzero := no_zero (permittedRoot p hp) C (fun v hv=>by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
      exact ⟨permittedRoot q (mem_filter.mp hq).1,same hq⟩) copC (by
        apply Finset.sum_pos'
        · exact fun _ _=>Nat.zero_le _
        · refine ⟨U p,pc,?_⟩
          exact Finset.prod_pos fun q hq=>(G.ordinary q (mem_filter.mp hq).1).1.pos)
    exact nonzero (by exact_mod_cast early.2)
  · exact (tied plus.1).1 (by exact_mod_cast plus.2.1)
  · exact (tied minus.1).2 (by exact_mod_cast minus.2.1)
#print axioms large16
end K17SupplyBand
