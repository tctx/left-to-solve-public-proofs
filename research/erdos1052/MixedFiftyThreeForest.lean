import MixedBlindFibreCertificate
import MixedFiftyThreePairs

/-! At valuation at least 44 the complete multiplicative cycle of two
modulo 53 fits in the guaranteed dyadic path. -/
namespace MixedFiftyThreeForest
open private PrimePower315Leaves.forest from GlobalPrimePower315
open Finset LargestChildForest BinaryFibreFactorization MixedCyclotomicEleven UniqueFactorizationMonoid

private theorem positions : ∀v : Fin 53,v≠1 → ∃i : Fin 52,(v.val+(2^i.val-1))%53=0 := by decide +kernel

/-- For these two pairs of residues modulo thirteen, all twelve normalized
phases encounter a composite by the thirty-sixth dyadic vertex. -/
theorem quick_positions : ∀a : Fin 13,a≠0 →
    ∀q r : Fin 13,(q=4 ∧ r=11) ∨ (q=6 ∧ r=10) →
    ∃i : Fin 36,((MixedFiftyThreePairs.next q
      (MixedFiftyThreePairs.next r MixedFiftyThreePairs.start) a).val+(2^i.val-1))%53=0 := by
  decide +kernel

private theorem terminal {F L : ℕ} (big : 0<F) (cut : F%53≠1) (wide : 52≤L) : MixedFiniteFork.HitAt L F := by
  let v := MixedFiftyThreePairs.i53 F
  obtain ⟨j,hit⟩ := positions v (fun h=>cut (congrArg Fin.val h))
  have pw : 0<(2:ℕ)^j.val := by positivity
  have eq : F-1+2^j.val=F+(2^j.val-1) := by omega
  have red : (F+(2^j.val-1))%53=(v.val+(2^j.val-1))%53 := (Nat.mod_modEq F 53).symm.add_right _
  have lower : 1≤(2:ℕ)^(L-j.val) := Nat.one_le_pow _ _ (by decide)
  exact ⟨j.val,by omega,53,by decide,by decide,by omega,Nat.dvd_of_mod_eq_zero (by rw [eq]; exact red.trans hit)⟩

def eligible (k d : ℕ) : Prop := ∃q r : ℕ,q.Prime ∧ r.Prime ∧ q≠r ∧ q≠2 ∧ r≠2 ∧ radical d=q*r ∧
  1<(MixedFiftyThreePairs.i13 q).val ∧ 1<(MixedFiftyThreePairs.i13 r).val ∧
  MixedFiftyThreePairs.i13 (2^(k-2)*(d/radical d))≠MixedFiftyThreePairs.code
    (MixedFiftyThreePairs.i13 q) (MixedFiftyThreePairs.i13 r)

theorem value {k d : ℕ} (big : 1<d) (hk : 2≤k) (yes : eligible k d) : fibre (257^(2^k)) d%53≠1 := by
  obtain ⟨q,r,qp,rp,ne,qo,ro,rad,hq,hr,escape⟩ := yes
  let z := d/radical d
  have not13 : ¬13∣z := by
    intro dv
    have fd : 13∣d := dv.trans (Nat.div_dvd_of_dvd radical_dvd_self)
    have br := (by decide : Nat.Prime 13).dvd_of_dvd_pow (fd.trans (Nat.dvd_radical_pow_self (by omega)))
    rw [rad] at br
    rcases (by decide : Nat.Prime 13).dvd_mul.mp br with a|b
    · have eq := (Nat.prime_dvd_prime_iff_eq (by decide) qp).mp a
      change 1<q%13 at hq
      omega
    · have eq := (Nat.prime_dvd_prime_iff_eq (by decide) rp).mp b
      change 1<r%13 at hr
      omega
  have un : MixedFiftyThreePairs.i13 (2^(k-2)*z)≠0 := by
    intro h
    rcases (by decide : Nat.Prime 13).dvd_mul.mp (Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)) with left|right
    · exact (by decide : ¬13∣2) ((by decide : Nat.Prime 13).dvd_of_dvd_pow left)
    · exact not13 right
  have f : Fresh [q,r] (2*(q*r)) := by
    have rfree : ¬r∣2 := fun h=>ro ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
    have qfree : ¬q∣2*r := by
      intro h
      rcases qp.dvd_mul.mp h with a|b
      · exact qo ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp a)
      · exact ne ((Nat.prime_dvd_prime_iff_eq qp rp).mp b)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Fresh.step (Fresh.step Fresh.base rp rfree) qp qfree
  have phase := MixedFiftyThreePairs.actual (source_chain f) hq hr un
  have power : 2^k=4*2^(k-2) := by
    conv_lhs => rw [show k=2+(k-2) by omega,pow_add]
    rfl
  have eq : fibre (257^(2^k)) d = MixedCyclotomicEleven.value (2*(q*r)) (257^(4*(2^(k-2)*z))) := by
    rw [fibre_radical _ (by omega : 0<d),←pow_mul,power,Nat.mul_assoc]
    change fibre (257^(4*(2^(k-2)*z))) (radical d)=_
    rw [rad]
    rfl
  intro h
  rw [eq] at h
  exact escape (phase.mp (Fin.ext h))

theorem leaf_pair {k d e : ℕ} {P : Finset ℕ} (G : Forest P (fibre (257^(2^k)) d) e)
    (big : 1<d) (odd : Odd d) (hk : 44≤k) (yes : eligible k d) :
    2≤(P.filter (fun p=>children P p=∅)).card := by
  have one := (OddFibreResidues.common (by omega : 3≤k) big odd).1
  have pos : 0<fibre (257^(2^k)) d := by clear * - one; omega
  exact MixedFiniteFork.two_leaves G (terminal pos (value big (by omega) yes) (by omega : 52≤8+k))
    one (MixedBlindFibreBudget.dyadic_fibre odd big k)

noncomputable def active (k u : ℕ) : Finset ℕ := by
  classical
  exact u.divisors.filter (fun d=>d≠1 ∧ eligible k d)

theorem budget {a k u : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^(2^k*u))*(∏p∈P,(p+1))=2^(a+1)*257^(2^k*u)*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) (hu : Odd u) (hk : 44≤k) :
    u.divisors.card+1+(MixedSevenUnion.obstructed k u ∪ active k u).card≤
      (P.filter (fun p=>children P p=∅)).card := by
  classical
  have info {d} (h : d∈MixedSevenUnion.obstructed k u ∪ active k u) : d∈u.divisors ∧ d≠1 := by
    rcases mem_union.mp h with l|r
    · exact ⟨(mem_filter.mp l).1,(mem_filter.mp l).2.1⟩
    · exact ⟨(mem_filter.mp r).1,(mem_filter.mp r).2.1⟩
  apply MixedFibreLeafCensus.of_local pr bal seed (by omega) hu (fun _ h=>(info h).1)
    (fun h=>(info h).2 rfl)
  intro d hd T c G
  obtain ⟨mem,ne⟩ := info hd
  have odd := Odd.of_dvd_nat hu (Nat.dvd_of_mem_divisors mem)
  have pos := Nat.pos_of_mem_divisors mem
  have big : 1<d := by omega
  rcases mem_union.mp hd with old|new
  · have one := (OddFibreResidues.common (by omega : 3≤k) big odd).1
    have dy := MixedBlindFibreBudget.dyadic_fibre odd big k
    have div : (2:ℕ)^27∣2^(8+k) := pow_dvd_pow _ (by omega)
    exact PrimePower315Leaves.forest G (mem_filter.mp old).2.2 one (div.trans dy)
  · exact leaf_pair G big odd hk (mem_filter.mp new).2.2

#print axioms budget
#print axioms value
#print axioms leaf_pair
end MixedFiftyThreeForest
