import JointOuterSound
import RepeatedBaseJoint

/-! The finite outer-inventory coverage hypotheses follow from ordinary supply,
the mandatory core, and a single core-mass comparison. -/
namespace JointOuterSound
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem from_balance (r : Data) (cert:certified r=true) {a e : ℕ} {P core : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : core⊆P) (listed : ∀q∈core,q∈kept r)
    (owned : ∀q∈r.owned,q.Prime ∧ q≠2 ∧ q≠257 ∧ ∃v∈core,q∣v+1)
    (thresh : 0<r.threshold)
    (num : 2≤(∏p∈core,((p:ℚ)+1)/(p:ℚ))*(1+1/(r.threshold:ℚ)))
    (bcap : r.T+1<2^(r.bmax+1)) (ccap : r.T+1<257^(r.cmax+1)) :
    ∀p∈P,p≤r.T→p∈kept r := by
  classical
  have hpr (p) (hp:p∈P) : p.Prime ∧ p≠2 := ⟨(pr p hp).1,(pr p hp).2.1⟩
  have hk : ∀ w : ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp
      (hw.dvd_of_dvd_pow hd))
  obtain ⟨inside,_,unique,_,_,sq,_,_⟩ := facts hpr hk bal
  have masslt : (∏p∈P,((p:ℚ)+1)/(p:ℚ))<2 := by
    let M := ∏p∈P,((p:ℚ)+1)/(p:ℚ)
    obtain ⟨one,_,h⟩ := RepeatedSource257.full_mass (T:=P) (Subset.rfl) pr bal
    change 1≤M at one
    simp only [sdiff_self,bot_eq_empty,prod_empty,mul_one] at h
    change M*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)=2 at h
    have mx : M < M*(1+1/(2:ℚ)^a) := by
      apply lt_mul_of_one_lt_right (by linarith only [one])
      linarith only [show (0:ℚ)<1/2^a by positivity]
    calc
      M < M*(1+1/(2:ℚ)^a) := mx
      _ ≤ M*(1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e) := by
        apply le_mul_of_one_le_right (by linarith only [one,mx])
        linarith only [show (0:ℚ)≤1/257^e by positivity]
      _ = _ := h
  apply forest_census r cert hpr
    (fun p hp q pq q2 qz dv => inside q pq q2 (by simpa using qz) p hp dv)
    (fun p hp q pq q2 qz => sq q pq q2 (by simpa using qz) p hp)
    (fun p hp q pq q2 dv => by
      have h := two_mul_le pq q2 (hpr p hp).1 (hpr p hp).2 dv
      have := pq.two_le
      omega)
  · intro p hp outsider q hq dv
    obtain ⟨pq,q2,qz,v,hv,dd⟩ := owned q hq
    have eq := unique q pq q2 (by simpa using qz) p hp v (mandatory hv) dv dd
    exact outsider (eq ▸ listed v hv)
  · intro p hp bad
    by_contra! hi
    have hnot : p∉core := fun h => bad (listed _ h)
    let f (t : ℕ) : ℚ := ((t:ℚ)+1)/(t:ℚ)
    have below : insert p core⊆P := insert_subset hp mandatory
    have small : (∏q∈insert p core,f q)≤∏q∈P,f q :=
      prod_le_prod_of_subset_of_one_le below (fun q _ => by dsimp [f]; positivity) (fun q hq _ => by
        have pos : (0:ℚ)<q := by exact_mod_cast (hpr q hq).1.pos
        apply (le_div_iff₀ pos).mpr
        linarith)
    rw [prod_insert hnot,mul_comm] at small
    have ppos : (0:ℚ)<p := by exact_mod_cast (hpr p hp).1.pos
    have fr : (1+1/(r.threshold:ℚ))≤f p := by
      have inv := one_div_le_one_div_of_le ppos (show (p:ℚ)≤r.threshold by exact_mod_cast hi)
      dsimp [f]
      rw [add_div,div_self ppos.ne']
      linarith
    have nonnegative : 0≤∏q∈core,f q := prod_nonneg fun q hq =>
      div_nonneg (by positivity) (by positivity)
    exact (not_le_of_gt masslt) (num.trans ((mul_le_mul_of_nonneg_left fr nonnegative).trans small))
  · exact fun hp => (pr 257 hp).2.2 rfl
  · exact bcap
  · exact ccap

#print axioms from_balance
end JointOuterSound
