import K19SideCoverage
import K19OuterWitness

/-! From an exact shallow support and two finite certificates to a physical exclusion. -/
namespace K19SideCertificate
open Finset K19OuterSound K19OuterWitness JointClosedCut

theorem exclude_between (r : Data) (cert : certified r=true)
    {P F K U Q : Finset ℕ} {a e : ℕ} {cap lo hi : ℚ}
    (hcut : 2 ≤ r.T) (nested : r.threshold≤r.T)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,r.T<x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,B x)≤cap)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K⊆F.filter (·≤r.threshold)) (possible : F.filter (·≤r.threshold)⊆U)
    (listed : ∀q∈U,q∈kept r) (roster : ∀q∈kept r,q∈Q)
    (owned : ∀q∈r.owned,q∈K ∧ ∃v∈K,q∣v+1)
    (bcap : r.T+1<2^(r.bmax+1)) (ccap : r.T+1<257^(r.cmax+1))
    (window : lo < massOf F ∧ massOf F < hi)
    (search : Context (F.filter (·≤r.T)) r.T cap lo hi → Reject (F.filter (·≤r.T)) K Q) : False := by
  have sk : K⊆F := forced.trans (filter_subset _ _)
  have extend := K19SideCoverage.extend r cert pr bal side closed sk (fun q hq=>listed q (possible (forced hq)))
    (fun q hq => by
      obtain ⟨hk,hv⟩ := owned q hq
      exact ⟨(pr q (side (sk hk))).1,(pr q (side (sk hk))).2.1,(pr q (side (sk hk))).2.2,hv⟩)
    (fun p hp le => listed p (possible (mem_filter.mpr ⟨hp,le⟩))) bcap ccap
  apply search (from_balance hcut smooth pr bal side closed window)
  · intro p hp
    have atCut : p ∈ F.filter (·≤r.threshold) := forced hp
    exact mem_filter.mpr ⟨sk hp,(mem_filter.mp atCut).2.trans nested⟩
  · intro p hp
    obtain ⟨hf,le⟩ := mem_filter.mp hp
    exact roster p (extend p hf le)
#print axioms exclude_between
theorem exclude (r : Data) (cert : certified r=true)
    {P F K Q : Finset ℕ} {a e : ℕ} {cap lo hi : ℚ}
    (hcut : 2 ≤ r.T) (nested : r.threshold≤r.T)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,r.T<x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,B x)≤cap)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (small : F.filter (·≤r.threshold)=K)
    (listed : ∀q∈K,q∈kept r) (roster : ∀q∈kept r,q∈Q)
    (owned : ∀q∈r.owned,q∈K ∧ ∃v∈K,q∣v+1)
    (bcap : r.T+1<2^(r.bmax+1)) (ccap : r.T+1<257^(r.cmax+1))
    (window : lo < massOf F ∧ massOf F < hi)
    (search : Context (F.filter (·≤r.T)) r.T cap lo hi → Reject (F.filter (·≤r.T)) K Q) : False := by
  apply exclude_between r cert hcut nested smooth pr bal side closed (U:=K)
    (by rw [small]) (by rw [small]) listed roster owned bcap ccap window search
#print axioms exclude
end K19SideCertificate
