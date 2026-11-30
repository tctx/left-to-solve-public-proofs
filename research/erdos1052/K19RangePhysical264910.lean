import K19SideCertificate
import K19LiftedCensus
import K19SmoothCap
import K19RangeInventory04
import K19RangeInventory05
namespace K19RangePhysical264910
open Finset K19OuterSound K19OuterWitness JointClosedCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem state0 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory04.core26.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory04.shallow26.toFinset)
    (window : ((158382418822557144083871149928:ℚ)/2^96) < massOf F ∧ massOf F < ((158382418822557144083871281001:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory04.data26) (K19LiftedCensus.checked K19RangeInventory04.data26 (by decide) K19RangeInventory04.valid26.2 K19RangeInventory04.valid26.1)
    (Q:=(K19RangeInventory04.shallow26 ++ K19RangeInventory04.outer26).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state0
theorem state1 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory04.core27.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory04.shallow27.toFinset)
    (window : ((79265132860727383366018816593:ℚ)/2^96) < massOf F ∧ massOf F < ((79265132860727383366018947666:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory04.data27) (K19LiftedCensus.checked K19RangeInventory04.data27 (by decide) K19RangeInventory04.valid27.2 K19RangeInventory04.valid27.1)
    (Q:=(K19RangeInventory04.shallow27 ++ K19RangeInventory04.outer27).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state1
theorem state2 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory04.core28.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory04.shallow28.toFinset)
    (window : ((79265132860727383366018816593:ℚ)/2^96) < massOf F ∧ massOf F < ((79265132860727383366018947666:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory04.data28) (K19LiftedCensus.checked K19RangeInventory04.data28 (by decide) K19RangeInventory04.valid28.2 K19RangeInventory04.valid28.1)
    (Q:=(K19RangeInventory04.shallow28 ++ K19RangeInventory04.outer28).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state2
theorem state3 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory04.core29.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory04.shallow29.toFinset)
    (window : ((79265132860727383366018816593:ℚ)/2^96) < massOf F ∧ massOf F < ((79265132860727383366018947666:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory04.data29) (K19LiftedCensus.checked K19RangeInventory04.data29 (by decide) K19RangeInventory04.valid29.2 K19RangeInventory04.valid29.1)
    (Q:=(K19RangeInventory04.shallow29 ++ K19RangeInventory04.outer29).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state3
theorem state4 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory05.core30.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory05.shallow30.toFinset)
    (window : ((79265132860727383366018816593:ℚ)/2^96) < massOf F ∧ massOf F < ((79265132860727383366018947666:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory05.data30) (K19LiftedCensus.checked K19RangeInventory05.data30 (by decide) K19RangeInventory05.valid30.2 K19RangeInventory05.valid30.1)
    (Q:=(K19RangeInventory05.shallow30 ++ K19RangeInventory05.outer30).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state4
theorem state5 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory05.core31.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory05.shallow31.toFinset)
    (window : ((79265132860727383366018816593:ℚ)/2^96) < massOf F ∧ massOf F < ((79265132860727383366018947666:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory05.data31) (K19LiftedCensus.checked K19RangeInventory05.data31 (by decide) K19RangeInventory05.valid31.2 K19RangeInventory05.valid31.1)
    (Q:=(K19RangeInventory05.shallow31 ++ K19RangeInventory05.outer31).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state5
theorem state6 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory05.core32.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory05.shallow32.toFinset)
    (window : ((79265132860727383366018816593:ℚ)/2^96) < massOf F ∧ massOf F < ((79265132860727383366018947666:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory05.data32) (K19LiftedCensus.checked K19RangeInventory05.data32 (by decide) K19RangeInventory05.valid32.2 K19RangeInventory05.valid32.1)
    (Q:=(K19RangeInventory05.shallow32 ++ K19RangeInventory05.outer32).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state6
theorem state7 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory05.core33.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory05.shallow33.toFinset)
    (window : ((79265132860727383366018816593:ℚ)/2^96) < massOf F ∧ massOf F < ((79265132860727383366018947666:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory05.data33) (K19LiftedCensus.checked K19RangeInventory05.data33 (by decide) K19RangeInventory05.valid33.2 K19RangeInventory05.valid33.1)
    (Q:=(K19RangeInventory05.shallow33 ++ K19RangeInventory05.outer33).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state7
theorem state8 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory05.core34.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory05.shallow34.toFinset)
    (window : ((79265132860727383366018816593:ℚ)/2^96) < massOf F ∧ massOf F < ((79265132860727383366018947666:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory05.data34) (K19LiftedCensus.checked K19RangeInventory05.data34 (by decide) K19RangeInventory05.valid34.2 K19RangeInventory05.valid34.1)
    (Q:=(K19RangeInventory05.shallow34 ++ K19RangeInventory05.outer34).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2224893852667 (low ctx (by decide +kernel)) (K19OuterWitness.split 4415217958903 (low ctx (by decide +kernel)) (K19OuterWitness.split 8829374758783 (low ctx (by decide +kernel)) (K19OuterWitness.split 8864946716671 (low ctx (by decide +kernel)) (K19OuterWitness.split 17656073682943 (low ctx (by decide +kernel)) (K19OuterWitness.split 17729893433341 (low ctx (by decide +kernel)) (K19OuterWitness.split 35586398636287 (K19OuterWitness.split 35735167869571 (low ctx (by decide +kernel)) (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (K19OuterWitness.split 70915261988863 (low ctx (by decide +kernel)) (clash ctx 16447 70915261988863 35735167869571 (by decide +kernel) (by decide +kernel))))) (clash ctx 32887 35586398636287 17656073682943 (by decide +kernel) (by decide +kernel)))))))))
#print axioms state8
theorem state9 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory05.core35.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory05.shallow35.toFinset)
    (window : ((79265132860727383366018816593:ℚ)/2^96) < massOf F ∧ massOf F < ((79265132860727383366018947666:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory05.data35) (K19LiftedCensus.checked K19RangeInventory05.data35 (by decide) K19RangeInventory05.valid35.2 K19RangeInventory05.valid35.1)
    (Q:=(K19RangeInventory05.shallow35 ++ K19RangeInventory05.outer35).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state9
end K19RangePhysical264910
