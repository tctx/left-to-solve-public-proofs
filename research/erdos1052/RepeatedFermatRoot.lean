import RepeatedChargedQuadratic

/-! The first dyadic candidate is excluded at every large repeated exponent. -/
namespace RepeatedFermatRoot
theorem square_spacing {p k d : ℕ} (pp : p.Prime) (p2 : p≠2) (sq : IsSquare (257:ZMod p))
    (src : p∣257^(2^k*d)+1) : p≡1 [MOD 2^(k+2)] := by
  letI : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨x,hx⟩ := sq
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr src
  push_cast at h
  change (257:ZMod p)^(2^k*d)+1=0 at h
  rw [hx,←pow_two,←pow_mul] at h
  have ex : 2*(2^k*d)=d*2^(k+1) := by rw [pow_succ]; ring
  rw [ex,pow_mul] at h
  have div : p∣(x.val^d)^(2^(k+1))+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa using h
  obtain ⟨t,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 div
  rw [eq]
  simp [Nat.ModEq,Nat.add_mod]
theorem skip {k d p : ℕ} (hk : 8 ≤ k) (pp : p.Prime) (p2 : p≠2)
    (src : p∣257^(2^k*d)+1) : p≠2^(k+1)+1 := by
  rintro rfl
  let p := 2^(k+1)+1
  change Nat.Prime p at pp
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  obtain ⟨m,hm⟩ := Nat.pow_of_pow_add_prime (by decide : 1<(2:ℕ)) (Nat.succ_ne_zero k) pp
  change k+1=2^m at hm
  have big : 4 ≤ m := by
    by_contra! sm
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : m ≤ 3)
    norm_num at this
    omega
  obtain ⟨t,ht⟩ := (show 16∣k+1 by rw [hm]; exact pow_dvd_pow 2 big)
  have mod : p≡2 [MOD 257] := by
    have h := ((by decide : 2^16≡1 [MOD 257]).pow t).add_right 1
    simpa only [p,ht,pow_mul,one_pow] using h
  have nz : ((257:ℕ):ZMod p)≠0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq pp (@Fact.out (Nat.Prime 257) _)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp z)
    change p%257=2 at mod
    omega
  have sym : legendreSym p (257:ℕ)=1 := by
    rw [legendreSym.quadratic_reciprocity_one_mod_four (p:=257) (by decide) p2]
    have pm : (p:ZMod 257)=2 := by exact (ZMod.natCast_eq_natCast_iff ..).mpr mod
    apply (legendreSym.eq_one_iff' 257 (a:=p) (by rw [pm]; decide)).mpr
    exact ⟨60,pm.trans (by decide)⟩
  have sq := (legendreSym.eq_one_iff' p nz).mp sym
  have res := square_spacing pp p2 sq src
  change (2^(k+1)+1)%2^(k+2)=1%2^(k+2) at res
  have hi : 1<(2:ℕ)^(k+1) := Nat.one_lt_pow (by omega) (by decide)
  have under : 2^(k+1)+1<(2:ℕ)^(k+2) := by rw [pow_succ (n:=k+1)];omega
  rw [Nat.mod_eq_of_lt under,Nat.mod_eq_of_lt (by omega)] at res
  omega
#print axioms skip
end RepeatedFermatRoot
