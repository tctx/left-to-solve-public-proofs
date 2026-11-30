import K19SideCertificate
import K19LiftedCensus
import K19SmoothCap
import K19RangeInventory00
namespace K19RangePhysical235566
open Finset K19OuterSound K19OuterWitness JointClosedCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem state0 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory00.core0.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory00.shallow0.toFinset)
    (window : ((153330069739495624028754856185:ℚ)/2^96) < massOf F ∧ massOf F < ((153330069739495624028754987258:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory00.data0) (K19LiftedCensus.checked K19RangeInventory00.data0 (by decide) K19RangeInventory00.valid0.2 K19RangeInventory00.valid0.1)
    (Q:=(K19RangeInventory00.shallow0 ++ K19RangeInventory00.outer0).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 139055800063 (low ctx (by decide +kernel)) (high ctx (by decide +kernel)))
#print axioms state0
theorem state1 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory00.core1.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory00.shallow1.toFinset)
    (window : ((153330069739495624028754856185:ℚ)/2^96) < massOf F ∧ massOf F < ((153330069739495624028754987258:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory00.data1) (K19LiftedCensus.checked K19RangeInventory00.data1 (by decide) K19RangeInventory00.valid1.2 K19RangeInventory00.valid1.1)
    (Q:=(K19RangeInventory00.shallow1 ++ K19RangeInventory00.outer1).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state1
theorem state2 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory00.core2.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory00.shallow2.toFinset)
    (window : ((153330069739495624028754856185:ℚ)/2^96) < massOf F ∧ massOf F < ((153330069739495624028754987258:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory00.data2) (K19LiftedCensus.checked K19RangeInventory00.data2 (by decide) K19RangeInventory00.valid2.2 K19RangeInventory00.valid2.1)
    (Q:=(K19RangeInventory00.shallow2 ++ K19RangeInventory00.outer2).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state2
theorem state3 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory00.core3.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory00.shallow3.toFinset)
    (window : ((153330069739495624028754856185:ℚ)/2^96) < massOf F ∧ massOf F < ((153330069739495624028754987258:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory00.data3) (K19LiftedCensus.checked K19RangeInventory00.data3 (by decide) K19RangeInventory00.valid3.2 K19RangeInventory00.valid3.1)
    (Q:=(K19RangeInventory00.shallow3 ++ K19RangeInventory00.outer3).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 553873908607 (K19OuterWitness.split 1112442173377 (K19OuterWitness.split 4448299828507 (K19OuterWitness.split 8864946716671 (K19OuterWitness.split 17660766025663 (K19OuterWitness.split 17723965075423 (low ctx (by decide +kernel)) (K19OuterWitness.split 17729893433341 (low ctx (by decide +kernel)) (K19OuterWitness.split 35184094183423 (low ctx (by decide +kernel)) (K19OuterWitness.split 35598166390783 (low ctx (by decide +kernel)) (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (high ctx (by decide +kernel))))))) (K19OuterWitness.split 17723965075423 (K19OuterWitness.split 17729893433341 (low ctx (by decide +kernel)) (K19OuterWitness.split 35184094183423 (low ctx (by decide +kernel)) (clash ctx 1073733343 35184094183423 17660766025663 (by decide +kernel) (by decide +kernel)))) (K19OuterWitness.split 17729893433341 (K19OuterWitness.split 35184094183423 (low ctx (by decide +kernel)) (clash ctx 1073733343 35184094183423 17660766025663 (by decide +kernel) (by decide +kernel))) (K19OuterWitness.split 35184094183423 (K19OuterWitness.split 35598166390783 (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (high ctx (by decide +kernel))) (high ctx (by decide +kernel))) (clash ctx 1073733343 35184094183423 17660766025663 (by decide +kernel) (by decide +kernel)))))) (K19OuterWitness.split 17660766025663 (K19OuterWitness.split 17723965075423 (K19OuterWitness.split 17729893433341 (K19OuterWitness.split 35184094183423 (low ctx (by decide +kernel)) (K19OuterWitness.split 35598166390783 (low ctx (by decide +kernel)) (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (high ctx (by decide +kernel))))) (K19OuterWitness.split 35184094183423 (K19OuterWitness.split 35598166390783 (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (high ctx (by decide +kernel))) (high ctx (by decide +kernel))) (high ctx (by decide +kernel)))) (K19OuterWitness.split 17729893433341 (K19OuterWitness.split 35184094183423 (K19OuterWitness.split 35598166390783 (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (high ctx (by decide +kernel))) (high ctx (by decide +kernel))) (high ctx (by decide +kernel))) (high ctx (by decide +kernel)))) (K19OuterWitness.split 17723965075423 (K19OuterWitness.split 17729893433341 (K19OuterWitness.split 35184094183423 (K19OuterWitness.split 35598166390783 (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (high ctx (by decide +kernel))) (high ctx (by decide +kernel))) (clash ctx 1073733343 35184094183423 17660766025663 (by decide +kernel) (by decide +kernel))) (high ctx (by decide +kernel))) (high ctx (by decide +kernel))))) (clash ctx 4327139911 4448299828507 138468477151 (by decide +kernel) (by decide +kernel))) (clash ctx 2113567 1112442173377 139055800063 (by decide +kernel) (by decide +kernel))) (clash ctx 4327139911 553873908607 138468477151 (by decide +kernel) (by decide +kernel)))
#print axioms state3
theorem state4 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory00.core4.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory00.shallow4.toFinset)
    (window : ((81876982721671449168379073402:ℚ)/2^96) < massOf F ∧ massOf F < ((81876982721671449168379204475:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory00.data4) (K19LiftedCensus.checked K19RangeInventory00.data4 (by decide) K19RangeInventory00.valid4.2 K19RangeInventory00.valid4.1)
    (Q:=(K19RangeInventory00.shallow4 ++ K19RangeInventory00.outer4).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2224893721597 (low ctx (by decide +kernel)) (K19OuterWitness.split 8545877614591 (low ctx (by decide +kernel)) (clash ctx 1043197951 8545877614591 133529337727 (by decide +kernel) (by decide +kernel))))
#print axioms state4
theorem state5 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory00.core5.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory00.shallow5.toFinset)
    (window : ((81876982721671449168379073402:ℚ)/2^96) < massOf F ∧ massOf F < ((81876982721671449168379204475:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory00.data5) (K19LiftedCensus.checked K19RangeInventory00.data5 (by decide) K19RangeInventory00.valid5.2 K19RangeInventory00.valid5.1)
    (Q:=(K19RangeInventory00.shallow5 ++ K19RangeInventory00.outer5).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state5
end K19RangePhysical235566
