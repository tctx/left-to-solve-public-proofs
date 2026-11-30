import K19SideCertificate
import K19LiftedCensus
import K19SmoothCap
import K19RangeInventory01
import K19RangeInventory02
import K19RangeInventory03
import K19RangeInventory04
import K19RangeInventory12
import K19MissingTerminal
namespace K19RangePhysical237183
open Finset K19OuterSound K19OuterWitness JointClosedCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem state0 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory01.core6.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory01.shallow6.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory01.data6) (K19LiftedCensus.checked K19RangeInventory01.data6 (by decide) K19RangeInventory01.valid6.2 K19RangeInventory01.valid6.1)
    (Q:=(K19RangeInventory01.shallow6 ++ K19RangeInventory01.outer6).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state0
theorem state1 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory01.core7.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory01.shallow7.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory01.data7) (K19LiftedCensus.checked K19RangeInventory01.data7 (by decide) K19RangeInventory01.valid7.2 K19RangeInventory01.valid7.1)
    (Q:=(K19RangeInventory01.shallow7 ++ K19RangeInventory01.outer7).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state1
theorem state2 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory01.core8.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory01.shallow8.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory01.data8) (K19LiftedCensus.checked K19RangeInventory01.data8 (by decide) K19RangeInventory01.valid8.2 K19RangeInventory01.valid8.1)
    (Q:=(K19RangeInventory01.shallow8 ++ K19RangeInventory01.outer8).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state2
theorem state3 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory01.core9.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory01.shallow9.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory01.data9) (K19LiftedCensus.checked K19RangeInventory01.data9 (by decide) K19RangeInventory01.valid9.2 K19RangeInventory01.valid9.1)
    (Q:=(K19RangeInventory01.shallow9 ++ K19RangeInventory01.outer9).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2282199418117 (low ctx (by decide +kernel)) (clash ctx 4999933 2282199418117 657871184407 (by decide +kernel) (by decide +kernel)))
#print axioms state3
theorem state4 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory01.core10.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory01.shallow10.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory01.data10) (K19LiftedCensus.checked K19RangeInventory01.data10 (by decide) K19RangeInventory01.valid10.2 K19RangeInventory01.valid10.1)
    (Q:=(K19RangeInventory01.shallow10 ++ K19RangeInventory01.outer10).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state4
theorem state5 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory01.core11.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory01.shallow11.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory01.data11) (K19LiftedCensus.checked K19RangeInventory01.data11 (by decide) K19RangeInventory01.valid11.2 K19RangeInventory01.valid11.1)
    (Q:=(K19RangeInventory01.shallow11 ++ K19RangeInventory01.outer11).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2282199418117 (low ctx (by decide +kernel)) (clash ctx 4999933 2282199418117 657871184407 (by decide +kernel) (by decide +kernel)))
#print axioms state5
theorem state6 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory02.core12.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory02.shallow12.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory02.data12) (K19LiftedCensus.checked K19RangeInventory02.data12 (by decide) K19RangeInventory02.valid12.2 K19RangeInventory02.valid12.1)
    (Q:=(K19RangeInventory02.shallow12 ++ K19RangeInventory02.outer12).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2282199418117 (low ctx (by decide +kernel)) (clash ctx 228223 2282199418117 60044558407 (by decide +kernel) (by decide +kernel)))
#print axioms state6
theorem state7 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory02.core13.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory02.shallow13.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory02.data13) (K19LiftedCensus.checked K19RangeInventory02.data13 (by decide) K19RangeInventory02.valid13.2 K19RangeInventory02.valid13.1)
    (Q:=(K19RangeInventory02.shallow13 ++ K19RangeInventory02.outer13).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state7
theorem state8 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory02.core14.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory02.shallow14.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory02.data14) (K19LiftedCensus.checked K19RangeInventory02.data14 (by decide) K19RangeInventory02.valid14.2 K19RangeInventory02.valid14.1)
    (Q:=(K19RangeInventory02.shallow14 ++ K19RangeInventory02.outer14).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state8
theorem state9 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory02.core15.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory02.shallow15.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory02.data15) (K19LiftedCensus.checked K19RangeInventory02.data15 (by decide) K19RangeInventory02.valid15.2 K19RangeInventory02.valid15.1)
    (Q:=(K19RangeInventory02.shallow15 ++ K19RangeInventory02.outer15).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state9
theorem state10 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory02.core16.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory02.shallow16.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory02.data16) (K19LiftedCensus.checked K19RangeInventory02.data16 (by decide) K19RangeInventory02.valid16.2 K19RangeInventory02.valid16.1)
    (Q:=(K19RangeInventory02.shallow16 ++ K19RangeInventory02.outer16).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state10
theorem state11 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory02.core17.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory02.shallow17.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory02.data17) (K19LiftedCensus.checked K19RangeInventory02.data17 (by decide) K19RangeInventory02.valid17.2 K19RangeInventory02.valid17.1)
    (Q:=(K19RangeInventory02.shallow17 ++ K19RangeInventory02.outer17).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state11
theorem state12 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory03.core18.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory03.shallow18.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory03.data18) (K19LiftedCensus.checked K19RangeInventory03.data18 (by decide) K19RangeInventory03.valid18.2 K19RangeInventory03.valid18.1)
    (Q:=(K19RangeInventory03.shallow18 ++ K19RangeInventory03.outer18).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state12
theorem state13 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory03.core19.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory03.shallow19.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory03.data19) (K19LiftedCensus.checked K19RangeInventory03.data19 (by decide) K19RangeInventory03.valid19.2 K19RangeInventory03.valid19.1)
    (Q:=(K19RangeInventory03.shallow19 ++ K19RangeInventory03.outer19).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state13
theorem state14 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory03.core20.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory03.shallow20.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory03.data20) (K19LiftedCensus.checked K19RangeInventory03.data20 (by decide) K19RangeInventory03.valid20.2 K19RangeInventory03.valid20.1)
    (Q:=(K19RangeInventory03.shallow20 ++ K19RangeInventory03.outer20).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state14
theorem state15 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory03.core21.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory03.shallow21.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory03.data21) (K19LiftedCensus.checked K19RangeInventory03.data21 (by decide) K19RangeInventory03.valid21.2 K19RangeInventory03.valid21.1)
    (Q:=(K19RangeInventory03.shallow21 ++ K19RangeInventory03.outer21).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 8545877614591 (low ctx (by decide +kernel)) (clash ctx 1043197951 8545877614591 133529337727 (by decide +kernel) (by decide +kernel)))
#print axioms state15
theorem state16 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory03.core22.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory03.shallow22.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory03.data22) (K19LiftedCensus.checked K19RangeInventory03.data22 (by decide) K19RangeInventory03.valid22.2 K19RangeInventory03.valid22.1)
    (Q:=(K19RangeInventory03.shallow22 ++ K19RangeInventory03.outer22).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2224893721597 (K19OuterWitness.split 8545877614591 (low ctx (by decide +kernel)) (clash ctx 1043197951 8545877614591 133529337727 (by decide +kernel) (by decide +kernel))) (clash ctx 16842751 2224893721597 551903264767 (by decide +kernel) (by decide +kernel)))
#print axioms state16
theorem state17 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory03.core23.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory03.shallow23.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory03.data23) (K19LiftedCensus.checked K19RangeInventory03.data23 (by decide) K19RangeInventory03.valid23.2 K19RangeInventory03.valid23.1)
    (Q:=(K19RangeInventory03.shallow23 ++ K19RangeInventory03.outer23).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state17
theorem state18 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory04.core24.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory04.shallow24.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory04.data24) (K19LiftedCensus.checked K19RangeInventory04.data24 (by decide) K19RangeInventory04.valid24.2 K19RangeInventory04.valid24.1)
    (Q:=(K19RangeInventory04.shallow24 ++ K19RangeInventory04.outer24).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2282199418117 (K19OuterWitness.split 3858916811527 (K19OuterWitness.split 7657878071617 (low ctx (by decide +kernel)) (K19OuterWitness.split 8864946716671 (low ctx (by decide +kernel)) (K19OuterWitness.split 17729893433341 (low ctx (by decide +kernel)) (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (K19OuterWitness.split 61983880611823 (low ctx (by decide +kernel)) (clash ctx 228223 61983880611823 7657878071617 (by decide +kernel) (by decide +kernel))))))) (clash ctx 2113567 3858916811527 139055800063 (by decide +kernel) (by decide +kernel))) (high ctx (by decide +kernel)))
#print axioms state18
theorem state19 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory04.core25.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory04.shallow25.toFinset)
    (window : ((153329341011057816977726578693:ℚ)/2^96) < massOf F ∧ massOf F < ((153329341011057816977726709766:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory04.data25) (K19LiftedCensus.checked K19RangeInventory04.data25 (by decide) K19RangeInventory04.valid25.2 K19RangeInventory04.valid25.1)
    (Q:=(K19RangeInventory04.shallow25 ++ K19RangeInventory04.outer25).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 964729202881 (K19OuterWitness.split 3858916811527 (K19OuterWitness.split 7657878071617 (low ctx (by decide +kernel)) (K19OuterWitness.split 8864946716671 (low ctx (by decide +kernel)) (K19OuterWitness.split 17729893433341 (low ctx (by decide +kernel)) (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (K19OuterWitness.split 61983880611823 (low ctx (by decide +kernel)) (clash ctx 228223 61983880611823 7657878071617 (by decide +kernel) (by decide +kernel))))))) (clash ctx 2113567 3858916811527 139055800063 (by decide +kernel) (by decide +kernel))) (clash ctx 2113567 964729202881 139055800063 (by decide +kernel) (by decide +kernel)))
#print axioms state19
theorem state20 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory12.core75.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory12.shallow75.toFinset)
    (window : ((81877371858449300548703006305:ℚ)/2^96) < massOf F ∧ massOf F < ((81877371858449300548703137378:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory12.data75) (K19LiftedCensus.checked K19RangeInventory12.data75 (by decide) K19RangeInventory12.valid75.2 K19RangeInventory12.valid75.1)
    (Q:=(K19RangeInventory12.shallow75 ++ K19RangeInventory12.outer75).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  have down : ChildClosed (F.filter (·≤10000000000000000)) 10000000000000000 := child_of_balance pr bal side closed
  exact (K19OuterWitness.split 35737357524991 (K19OuterWitness.split 70910916558847 (low ctx (by decide +kernel)) (K19OuterWitness.split 567354433470463 (K19OuterWitness.split 1125762467889151 (low ctx (by decide +kernel)) (clash ctx 8191 1125762467889151 70910916558847 (by decide +kernel) (by decide +kernel))) (K19OuterWitness.split 1125762467889151 (K19OuterWitness.split 1139136962034943 (K19OuterWitness.split 2187477610643713 (low ctx (by decide +kernel)) (clash ctx 8191 2187477610643713 70910916558847 (by decide +kernel) (by decide +kernel))) (K19OuterWitness.split 2187477610643713 (K19OuterWitness.split 2269426359468031 (K19OuterWitness.split 4538298659766271 (low ctx (by decide +kernel)) (clash ctx 8191 4538298659766271 70910916558847 (by decide +kernel) (by decide +kernel))) (K19OuterWitness.split 4538298659766271 (K19OuterWitness.split 9076597319532541 (K19OuterWitness.split 9147646733958913 (low ctx (by decide +kernel)) (clash ctx 8191 9147646733958913 70910916558847 (by decide +kernel) (by decide +kernel))) (missing_factor down 4538298659766271 9076597319532541 (by decide +kernel) (by decide +kernel) (by decide +kernel))) (clash ctx 8191 4538298659766271 70910916558847 (by decide +kernel) (by decide +kernel)))) (clash ctx 8191 2187477610643713 70910916558847 (by decide +kernel) (by decide +kernel)))) (clash ctx 8191 1125762467889151 70910916558847 (by decide +kernel) (by decide +kernel))))) (high ctx (by decide +kernel)))
#print axioms state20
end K19RangePhysical237183
