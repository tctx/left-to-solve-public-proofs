import PrimeIndexFirstBranch
import PrimeIndexSmallFactorGap
import PrimeIndexEightVertexChart
import PrimeIndexEarlyForkReset

namespace PrimeIndexLargeFork
open Finset LargestChildForest PrimeIndexEightVertexChart

theorem fixed257 {t f : ℕ} (seed : 257*f=256^(t+2)+1)
    (period : 132098∣t+1) : 257∣f-1 := by
  have base : 256^514 ≡ 1 [MOD 66049] := by decide +kernel
  obtain ⟨k,ek⟩ := (show 514∣132098 by decide).trans period
  have z : 256^(t+1) ≡ 1 [MOD 66049] := by rw [ek,pow_mul]; simpa using base.pow k
  have product : 257*f ≡ 257*1 [MOD 257*257] := by
    rw [seed,show t+2=(t+1)+1 by omega,pow_succ]
    exact (z.mul_right 256).add_right 1
  have reduced : f%257=1 := Nat.ModEq.mul_left_cancel' (by decide : 257≠0) product
  omega

/-- If the quotient is ordinary, a pair of distinct large factors occurs
at one of its first eight shifts. All preceding vertices are ordinary. -/
theorem large_shift {m e t f y K : ℕ} {P : Finset ℕ} (G : Forest P f e)
    (bal : (2^m+1)*(1+257^e)*(∏p∈P,(p+1))=2^(m+1)*257^e*(∏p∈P,p))
    (h5 : 5∈P) (ht : 3≤t) (ff : 257*f=256^(t+2)+1)
    (fy : 257*y=256^t+1) (root : f∈P) (period : 132098∣t+1)
    (small : ∀q≤K,q.Prime → q≠2 → q≠257 → q-1∣t+1) :
    ∃u j : ℕ, j<8 ∧ node y u 0=f ∧ (∀i≤j,node y u i∈P) ∧
      ∃r∈P,∃s∈P,r∣node y u j+1 ∧ s∣node y u j+1 ∧ K<r ∧ r<s := by
  obtain ⟨u,head,last,big,odd,edge,block⟩ := chart ht fy ff
  have hy := PrimeIndexEarlyForkReset.reset_excluded G.ordinary bal h5 (by omega : 0<t) fy period
  have prime257 : Nat.Prime 257 := by norm_num
  have positive (j) (hj : j<8) : 0<node y u j := by simp [node,hj]
  have skip (j) (hj:j<8) := PrimeIndexSmallFactorGap.no_shift_factor prime257
    (by decide) (positive j hj) (block j hj) (fixed257 ff period)
  obtain ⟨j,hj,visited,r,hr,s,hs,dr,ds,lt⟩ :=
    PrimeIndexFirstBranch.first_branch G (node y u) width (head ▸ root)
      (last ▸ hy) big odd edge skip
  refine ⟨u,j,hj,head,visited,r,hr,s,hs,dr,ds,?_,lt⟩
  by_contra! low
  obtain ⟨pr,ne,away⟩ := G.ordinary r hr
  have nd : r-1∣(t+2)-1 := by simpa using small r low pr ne away
  have fp := (G.ordinary f root).1.pos
  have res := PrimeIndexSmallFactorGap.initial_fixed pr ne away (by omega : 0<t+2) fp nd ff
  exact PrimeIndexSmallFactorGap.no_shift_factor pr ne (positive j hj) (block j hj) res dr

#print axioms large_shift
end PrimeIndexLargeFork
