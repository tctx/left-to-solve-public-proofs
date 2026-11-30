import K19OuterArithmetic
import JointOuterBalanceCases

namespace K19SideCoverage
open K19OuterSound Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem extend (r : Data) (cert:certified r=true) {a e : ℕ} {P F core : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (mandatory : core⊆F) (listed : ∀q∈core,q∈kept r)
    (owned : ∀q∈r.owned,q.Prime ∧ q≠2 ∧ q≠257 ∧ ∃v∈core,q∣v+1)
    (small : ∀p∈F,p≤r.threshold → p∈kept r)
    (bcap : r.T+1<2^(r.bmax+1)) (ccap : r.T+1<257^(r.cmax+1)) :
    ∀p∈F,p≤r.T→p∈kept r := by
  classical
  have hpr (p) (hp:p∈P) : p.Prime ∧ p≠2 := ⟨(pr p hp).1,(pr p hp).2.1⟩
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  obtain ⟨inside,_,unique,_,_,sq,_,_⟩ := facts hpr hk bal
  apply forest_census r cert (fun p hp => hpr p (side hp))
    (fun p hp q pq q2 qz dv => closed p hp q (inside q pq q2 (by simpa using qz) p (side hp) dv) dv)
    (fun p hp q pq q2 qz => sq q pq q2 (by simpa using qz) p (side hp))
    (fun p hp q pq q2 dv => by
      have h := two_mul_le pq q2 (hpr p (side hp)).1 (hpr p (side hp)).2 dv
      have := pq.two_le
      omega)
  · intro p hp outsider q hq dv
    obtain ⟨pq,q2,qz,v,hv,dd⟩ := owned q hq
    have eq := unique q pq q2 (by simpa using qz) p (side hp) v (side (mandatory hv)) dv dd
    exact outsider (eq ▸ listed v hv)
  · exact fun p hp bad => lt_of_not_ge (fun hi => bad (small p hp hi))
  · exact fun hp => (pr 257 (side hp)).2.2 rfl
  · exact bcap
  · exact ccap

#print axioms extend
end K19SideCoverage
