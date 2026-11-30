import K19SideCertificate
import K19LiftedCensus
import K19SmoothCap
import K19RangeInventory06
import K19RangeInventory07
namespace K19RangePhysical311705
open Finset K19OuterSound K19OuterWitness JointClosedCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem state0 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory06.core36.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory06.shallow36.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory06.data36) (K19LiftedCensus.checked K19RangeInventory06.data36 (by decide) K19RangeInventory06.valid36.2 K19RangeInventory06.valid36.1)
    (Q:=(K19RangeInventory06.shallow36 ++ K19RangeInventory06.outer36).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state0
theorem state1 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory06.core37.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory06.shallow37.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory06.data37) (K19LiftedCensus.checked K19RangeInventory06.data37 (by decide) K19RangeInventory06.valid37.2 K19RangeInventory06.valid37.1)
    (Q:=(K19RangeInventory06.shallow37 ++ K19RangeInventory06.outer37).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state1
theorem state2 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory06.core38.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory06.shallow38.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory06.data38) (K19LiftedCensus.checked K19RangeInventory06.data38 (by decide) K19RangeInventory06.valid38.2 K19RangeInventory06.valid38.1)
    (Q:=(K19RangeInventory06.shallow38 ++ K19RangeInventory06.outer38).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state2
theorem state3 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory06.core39.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory06.shallow39.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory06.data39) (K19LiftedCensus.checked K19RangeInventory06.data39 (by decide) K19RangeInventory06.valid39.2 K19RangeInventory06.valid39.1)
    (Q:=(K19RangeInventory06.shallow39 ++ K19RangeInventory06.outer39).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state3
theorem state4 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory06.core40.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory06.shallow40.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory06.data40) (K19LiftedCensus.checked K19RangeInventory06.data40 (by decide) K19RangeInventory06.valid40.2 K19RangeInventory06.valid40.1)
    (Q:=(K19RangeInventory06.shallow40 ++ K19RangeInventory06.outer40).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state4
theorem state5 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory06.core41.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory06.shallow41.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory06.data41) (K19LiftedCensus.checked K19RangeInventory06.data41 (by decide) K19RangeInventory06.valid41.2 K19RangeInventory06.valid41.1)
    (Q:=(K19RangeInventory06.shallow41 ++ K19RangeInventory06.outer41).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state5
theorem state6 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory07.core42.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory07.shallow42.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory07.data42) (K19LiftedCensus.checked K19RangeInventory07.data42 (by decide) K19RangeInventory07.valid42.2 K19RangeInventory07.valid42.1)
    (Q:=(K19RangeInventory07.shallow42 ++ K19RangeInventory07.outer42).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2224893721597 (low ctx (by decide +kernel)) (clash ctx 16842751 2224893721597 1108118273791 (by decide +kernel) (by decide +kernel)))
#print axioms state6
theorem state7 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory07.core43.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory07.shallow43.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory07.data43) (K19LiftedCensus.checked K19RangeInventory07.data43 (by decide) K19RangeInventory07.valid43.2 K19RangeInventory07.valid43.1)
    (Q:=(K19RangeInventory07.shallow43 ++ K19RangeInventory07.outer43).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state7
theorem state8 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory07.core44.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory07.shallow44.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory07.data44) (K19LiftedCensus.checked K19RangeInventory07.data44 (by decide) K19RangeInventory07.valid44.2 K19RangeInventory07.valid44.1)
    (Q:=(K19RangeInventory07.shallow44 ++ K19RangeInventory07.outer44).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state8
theorem state9 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory07.core45.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory07.shallow45.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory07.data45) (K19LiftedCensus.checked K19RangeInventory07.data45 (by decide) K19RangeInventory07.valid45.2 K19RangeInventory07.valid45.1)
    (Q:=(K19RangeInventory07.shallow45 ++ K19RangeInventory07.outer45).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 1108118273791 (low ctx (by decide +kernel)) (K19OuterWitness.split 2224893721597 (K19OuterWitness.split 8864946190327 (K19OuterWitness.split 8864946716671 (K19OuterWitness.split 17729893433341 (K19OuterWitness.split 35321808945151 (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (high ctx (by decide +kernel))) (clash ctx 16842751 35321808945151 1108118273791 (by decide +kernel) (by decide +kernel))) (high ctx (by decide +kernel))) (high ctx (by decide +kernel))) (high ctx (by decide +kernel))) (clash ctx 16842751 2224893721597 1108118273791 (by decide +kernel) (by decide +kernel))))
#print axioms state9
theorem state10 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory07.core46.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory07.shallow46.toFinset)
    (window : ((137934062444016918944515632434:ℚ)/2^96) < massOf F ∧ massOf F < ((137934062444016918944515763507:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory07.data46) (K19LiftedCensus.checked K19RangeInventory07.data46 (by decide) K19RangeInventory07.valid46.2 K19RangeInventory07.valid46.1)
    (Q:=(K19RangeInventory07.shallow46 ++ K19RangeInventory07.outer46).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 1108118273791 (low ctx (by decide +kernel)) (clash ctx 16842751 1108118273791 551903264767 (by decide +kernel) (by decide +kernel)))
#print axioms state10
theorem state11 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory07.core47.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory07.shallow47.toFinset)
    (window : ((91015977114925592449947260283:ℚ)/2^96) < massOf F ∧ massOf F < ((91015977114925592449947391356:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory07.data47) (K19LiftedCensus.checked K19RangeInventory07.data47 (by decide) K19RangeInventory07.valid47.2 K19RangeInventory07.valid47.1)
    (Q:=(K19RangeInventory07.shallow47 ++ K19RangeInventory07.outer47).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 1107978319873 (K19OuterWitness.split 1929466860031 (K19OuterWitness.split 2207596314493 (low ctx (by decide +kernel)) (high ctx (by decide +kernel))) (clash ctx 1783 1929466860031 482366715007 (by decide +kernel) (by decide +kernel))) (clash ctx 262111 1107978319873 549686607871 (by decide +kernel) (by decide +kernel)))
#print axioms state11
end K19RangePhysical311705
