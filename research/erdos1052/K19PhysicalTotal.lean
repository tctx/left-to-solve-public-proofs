import K19PhysicalWhole
import K19WholeTraceSound
import K19UnionArithmetic
namespace Official1783Nineteen
open Finset JointSearch JointListKernel

theorem total_of_balance {I : Input} {P T a e d} (actual : Physical P T a e d) (W : Realization I)
    (xs : ∀s,W.X s=(fibreSide P T s).filter (·≤I.cutoff))
    (ht : 2≤I.cutoff) (den : 0<I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀v∈L,I.cutoff<v) →
      (∀v∈L,∃k j:ℕ,1≤k ∧ v+1=2^k*257^j) → (∏v∈L,JointClosedCut.B v)≤(I.capN:ℚ)/I.capD) :
    K19WholeTrace.Total W := by
  have mass := whole_window actual
  have union : W.X false ∪ W.X true = P.filter (·≤I.cutoff) := by
    rw [xs,xs]
    ext v
    simp only [fibreSide,mem_union,mem_filter,mem_sdiff,Bool.false_eq_true,if_false,if_true]
    constructor
    · rintro (⟨⟨hp,_⟩,small⟩|⟨ht',small⟩)
      · exact ⟨hp,small⟩
      · exact ⟨actual.subset ht',small⟩
    · rintro ⟨hp,small⟩
      by_cases h : v∈T
      · exact Or.inr ⟨h,small⟩
      · exact Or.inl ⟨⟨hp,h⟩,small⟩
  constructor
  · intro K nd sub hit
    rw [union] at sub
    exact K19UnionArithmetic.reject_required mass.2.1 nd (sub.trans (filter_subset _ _)) hit
  · intro U covered up bound hit
    rw [union] at covered
    refine K19UnionArithmetic.reject_union (I:=I) (a:=a) (e:=e) (P:=P) (U:=U) ?_ ?_
      actual.balance ht den smooth ?_ bound hit
    · change 2-3/(2:ℚ)^80<euler P
      simpa only [radius,mul_one_div] using mass.1
    · exact fun p h=>⟨(actual.primes p h).1,(actual.primes p h).2.1⟩
    · exact fun p h small=>covered p (mem_filter.mpr ⟨h,small⟩)

#print axioms total_of_balance
end Official1783Nineteen
