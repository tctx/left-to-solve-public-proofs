import K19ShallowForkData
import K19Physical
import JointCasePools

namespace K19ShallowForks
open K19ForkWitness Official1783Nineteen Finset JointSearch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checks : rows.all (valid Arm1783.arcs.get)=true := by decide +kernel

/-- None of the three hundred distinct fork witnesses can occur in a physical support. -/
theorem excluded {P T : Finset ℕ} {a e d : ℕ} (act : Physical P T a e d) {v : ℕ}
    (listed : v∈labels) : v∉P := by
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp => ⟨(act.primes p hp).1,(act.primes p hp).2.1⟩
  have core (q : ℕ) (pq : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq (by norm_num)).mp (pq.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary core act.balance
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp listed
  apply impossible (A:=fun p=>p∈P) (edges:=Arm1783.arcs.get) _ _ (List.all_eq_true.mp checks w hw)
  · intro p hp q hq
    obtain ⟨pq,q2,qz,_,dv⟩ := Arm1783.edge_prime p q hq
    exact shift q pq q2 (by simpa using qz) p hp dv
  · intro p hp r hr q hq hs
    obtain ⟨pq,q2,qz,_,dv⟩ := Arm1783.edge_prime p q hq
    exact uniq q pq q2 (by simpa using qz) p hp r hr dv (Arm1783.edge_prime r q hs).2.2.2.2

#print axioms excluded
end K19ShallowForks
