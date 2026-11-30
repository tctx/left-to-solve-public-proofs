import K19SideCertificate
import K19LiftedCensus
import K19SmoothCap
import K19RangeInventory08
import K19RangeInventory09
import K19RangeInventory10
import K19RangeInventory11
import K19RangeInventory12
namespace K19RangePhysical433777
open Finset K19OuterSound K19OuterWitness JointClosedCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem state0 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory08.core48.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory08.shallow48.toFinset)
    (window : ((91004486417743535218817532631:ℚ)/2^96) < massOf F ∧ massOf F < ((91004486417743535218817663704:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory08.data48) (K19LiftedCensus.checked K19RangeInventory08.data48 (by decide) K19RangeInventory08.valid48.2 K19RangeInventory08.valid48.1)
    (Q:=(K19RangeInventory08.shallow48 ++ K19RangeInventory08.outer48).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state0
theorem state1 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory08.core49.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory08.shallow49.toFinset)
    (window : ((91004486417743535218817532631:ℚ)/2^96) < massOf F ∧ massOf F < ((91004486417743535218817663704:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory08.data49) (K19LiftedCensus.checked K19RangeInventory08.data49 (by decide) K19RangeInventory08.valid49.2 K19RangeInventory08.valid49.1)
    (Q:=(K19RangeInventory08.shallow49 ++ K19RangeInventory08.outer49).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state1
theorem state2 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory08.core50.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory08.shallow50.toFinset)
    (window : ((91004486417743535218817532631:ℚ)/2^96) < massOf F ∧ massOf F < ((91004486417743535218817663704:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory08.data50) (K19LiftedCensus.checked K19RangeInventory08.data50 (by decide) K19RangeInventory08.valid50.2 K19RangeInventory08.valid50.1)
    (Q:=(K19RangeInventory08.shallow50 ++ K19RangeInventory08.outer50).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state2
theorem state3 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory08.core51.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory08.shallow51.toFinset)
    (window : ((91004486417743535218817532631:ℚ)/2^96) < massOf F ∧ massOf F < ((91004486417743535218817663704:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory08.data51) (K19LiftedCensus.checked K19RangeInventory08.data51 (by decide) K19RangeInventory08.valid51.2 K19RangeInventory08.valid51.1)
    (Q:=(K19RangeInventory08.shallow51 ++ K19RangeInventory08.outer51).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 3858916811527 (low ctx (by decide +kernel)) (K19OuterWitness.split 8864946716671 (K19OuterWitness.split 8934322472671 (low ctx (by decide +kernel)) (K19OuterWitness.split 15435645336703 (low ctx (by decide +kernel)) (clash ctx 228223 15435645336703 3858916811527 (by decide +kernel) (by decide +kernel)))) (K19OuterWitness.split 8934322472671 (K19OuterWitness.split 15435645336703 (low ctx (by decide +kernel)) (clash ctx 228223 15435645336703 3858916811527 (by decide +kernel) (by decide +kernel))) (K19OuterWitness.split 15435645336703 (K19OuterWitness.split 17660904341503 (K19OuterWitness.split 17729893433341 (low ctx (by decide +kernel)) (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (K19OuterWitness.split 61983880611823 (low ctx (by decide +kernel)) (clash ctx 228223 61983880611823 3858916811527 (by decide +kernel) (by decide +kernel))))) (K19OuterWitness.split 17729893433341 (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (K19OuterWitness.split 61983880611823 (low ctx (by decide +kernel)) (clash ctx 228223 61983880611823 3858916811527 (by decide +kernel) (by decide +kernel)))) (K19OuterWitness.split 35737357524991 (K19OuterWitness.split 61983880611823 (K19OuterWitness.split 70919540178943 (K19OuterWitness.split 283678294933471 (K19OuterWitness.split 567354433470463 (low ctx (by decide +kernel)) (K19OuterWitness.split 1143593276501887 (low ctx (by decide +kernel)) (K19OuterWitness.split 2269426359468031 (K19OuterWitness.split 2287186553003773 (low ctx (by decide +kernel)) (low ctx (by decide +kernel))) (K19OuterWitness.split 2287186553003773 (K19OuterWitness.split 2296120875484927 (low ctx (by decide +kernel)) (low ctx (by decide +kernel))) (K19OuterWitness.split 2296120875484927 (low ctx (by decide +kernel)) (K19OuterWitness.split 3951530815004671 (low ctx (by decide +kernel)) (clash ctx 228223 3951530815004671 3858916811527 (by decide +kernel) (by decide +kernel)))))))) (clash ctx 8864946716671 283678294933471 17729893433341 (by decide +kernel) (by decide +kernel))) (clash ctx 2113567 70919540178943 3858916811527 (by decide +kernel) (by decide +kernel))) (clash ctx 228223 61983880611823 3858916811527 (by decide +kernel) (by decide +kernel))) (high ctx (by decide +kernel))))) (clash ctx 228223 15435645336703 3858916811527 (by decide +kernel) (by decide +kernel))))))
#print axioms state3
theorem state4 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory08.core52.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory08.shallow52.toFinset)
    (window : ((91004486417743535218817532631:ℚ)/2^96) < massOf F ∧ massOf F < ((91004486417743535218817663704:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory08.data52) (K19LiftedCensus.checked K19RangeInventory08.data52 (by decide) K19RangeInventory08.valid52.2 K19RangeInventory08.valid52.1)
    (Q:=(K19RangeInventory08.shallow52 ++ K19RangeInventory08.outer52).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 15435645336703 (low ctx (by decide +kernel)) (K19OuterWitness.split 17660904341503 (low ctx (by decide +kernel)) (K19OuterWitness.split 35737357524991 (K19OuterWitness.split 61983880611823 (low ctx (by decide +kernel)) (clash ctx 228223 61983880611823 15435645336703 (by decide +kernel) (by decide +kernel))) (K19OuterWitness.split 61983880611823 (K19OuterWitness.split 70919540178943 (K19OuterWitness.split 567354433470463 (low ctx (by decide +kernel)) (low ctx (by decide +kernel))) (high ctx (by decide +kernel))) (clash ctx 228223 61983880611823 15435645336703 (by decide +kernel) (by decide +kernel))))))
#print axioms state4
theorem state5 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory08.core53.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory08.shallow53.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory08.data53) (K19LiftedCensus.checked K19RangeInventory08.data53 (by decide) K19RangeInventory08.valid53.2 K19RangeInventory08.valid53.1)
    (Q:=(K19RangeInventory08.shallow53 ++ K19RangeInventory08.outer53).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state5
theorem state6 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory09.core54.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory09.shallow54.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory09.data54) (K19LiftedCensus.checked K19RangeInventory09.data54 (by decide) K19RangeInventory09.valid54.2 K19RangeInventory09.valid54.1)
    (Q:=(K19RangeInventory09.shallow54 ++ K19RangeInventory09.outer54).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state6
theorem state7 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory09.core55.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory09.shallow55.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory09.data55) (K19LiftedCensus.checked K19RangeInventory09.data55 (by decide) K19RangeInventory09.valid55.2 K19RangeInventory09.valid55.1)
    (Q:=(K19RangeInventory09.shallow55 ++ K19RangeInventory09.outer55).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state7
theorem state8 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory09.core56.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory09.shallow56.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory09.data56) (K19LiftedCensus.checked K19RangeInventory09.data56 (by decide) K19RangeInventory09.valid56.2 K19RangeInventory09.valid56.1)
    (Q:=(K19RangeInventory09.shallow56 ++ K19RangeInventory09.outer56).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state8
theorem state9 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory09.core57.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory09.shallow57.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory09.data57) (K19LiftedCensus.checked K19RangeInventory09.data57 (by decide) K19RangeInventory09.valid57.2 K19RangeInventory09.valid57.1)
    (Q:=(K19RangeInventory09.shallow57 ++ K19RangeInventory09.outer57).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state9
theorem state10 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory09.core58.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory09.shallow58.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory09.data58) (K19LiftedCensus.checked K19RangeInventory09.data58 (by decide) K19RangeInventory09.valid58.2 K19RangeInventory09.valid58.1)
    (Q:=(K19RangeInventory09.shallow58 ++ K19RangeInventory09.outer58).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state10
theorem state11 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory09.core59.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory09.shallow59.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory09.data59) (K19LiftedCensus.checked K19RangeInventory09.data59 (by decide) K19RangeInventory09.valid59.2 K19RangeInventory09.valid59.1)
    (Q:=(K19RangeInventory09.shallow59 ++ K19RangeInventory09.outer59).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state11
theorem state12 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory10.core60.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory10.shallow60.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory10.data60) (K19LiftedCensus.checked K19RangeInventory10.data60 (by decide) K19RangeInventory10.valid60.2 K19RangeInventory10.valid60.1)
    (Q:=(K19RangeInventory10.shallow60 ++ K19RangeInventory10.outer60).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2199006445567 (low ctx (by decide +kernel)) (clash ctx 67108351 2199006445567 1103798157247 (by decide +kernel) (by decide +kernel)))
#print axioms state12
theorem state13 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory10.core61.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory10.shallow61.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory10.data61) (K19LiftedCensus.checked K19RangeInventory10.data61 (by decide) K19RangeInventory10.valid61.2 K19RangeInventory10.valid61.1)
    (Q:=(K19RangeInventory10.shallow61 ++ K19RangeInventory10.outer61).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2199006445567 (K19OuterWitness.split 4448299828507 (low ctx (by decide +kernel)) (clash ctx 4327139911 4448299828507 553873908607 (by decide +kernel) (by decide +kernel))) (clash ctx 67108351 2199006445567 1103798157247 (by decide +kernel) (by decide +kernel)))
#print axioms state13
theorem state14 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory10.core62.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory10.shallow62.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory10.data62) (K19LiftedCensus.checked K19RangeInventory10.data62 (by decide) K19RangeInventory10.valid62.2 K19RangeInventory10.valid62.1)
    (Q:=(K19RangeInventory10.shallow62 ++ K19RangeInventory10.outer62).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 2199006445567 (K19OuterWitness.split 4448299828507 (low ctx (by decide +kernel)) (clash ctx 4327139911 4448299828507 553873908607 (by decide +kernel) (by decide +kernel))) (clash ctx 67108351 2199006445567 1103798157247 (by decide +kernel) (by decide +kernel)))
#print axioms state14
theorem state15 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory10.core63.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory10.shallow63.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory10.data63) (K19LiftedCensus.checked K19RangeInventory10.data63 (by decide) K19RangeInventory10.valid63.2 K19RangeInventory10.valid63.1)
    (Q:=(K19RangeInventory10.shallow63 ++ K19RangeInventory10.outer63).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state15
theorem state16 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory10.core64.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory10.shallow64.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory10.data64) (K19LiftedCensus.checked K19RangeInventory10.data64 (by decide) K19RangeInventory10.valid64.2 K19RangeInventory10.valid64.1)
    (Q:=(K19RangeInventory10.shallow64 ++ K19RangeInventory10.outer64).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state16
theorem state17 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory10.core65.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory10.shallow65.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory10.data65) (K19LiftedCensus.checked K19RangeInventory10.data65 (by decide) K19RangeInventory10.valid65.2 K19RangeInventory10.valid65.1)
    (Q:=(K19RangeInventory10.shallow65 ++ K19RangeInventory10.outer65).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state17
theorem state18 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory11.core66.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory11.shallow66.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory11.data66) (K19LiftedCensus.checked K19RangeInventory11.data66 (by decide) K19RangeInventory11.valid66.2 K19RangeInventory11.valid66.1)
    (Q:=(K19RangeInventory11.shallow66 ++ K19RangeInventory11.outer66).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state18
theorem state19 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory11.core67.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory11.shallow67.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory11.data67) (K19LiftedCensus.checked K19RangeInventory11.data67 (by decide) K19RangeInventory11.valid67.2 K19RangeInventory11.valid67.1)
    (Q:=(K19RangeInventory11.shallow67 ++ K19RangeInventory11.outer67).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state19
theorem state20 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory11.core68.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory11.shallow68.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory11.data68) (K19LiftedCensus.checked K19RangeInventory11.data68 (by decide) K19RangeInventory11.valid68.2 K19RangeInventory11.valid68.1)
    (Q:=(K19RangeInventory11.shallow68 ++ K19RangeInventory11.outer68).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state20
theorem state21 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory11.core69.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory11.shallow69.toFinset)
    (window : ((91004486417743535218817532631:ℚ)/2^96) < massOf F ∧ massOf F < ((91004486417743535218817663704:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory11.data69) (K19LiftedCensus.checked K19RangeInventory11.data69 (by decide) K19RangeInventory11.valid69.2 K19RangeInventory11.valid69.1)
    (Q:=(K19RangeInventory11.shallow69 ++ K19RangeInventory11.outer69).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state21
theorem state22 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory11.core70.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory11.shallow70.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory11.data70) (K19LiftedCensus.checked K19RangeInventory11.data70 (by decide) K19RangeInventory11.valid70.2 K19RangeInventory11.valid70.1)
    (Q:=(K19RangeInventory11.shallow70 ++ K19RangeInventory11.outer70).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state22
theorem state23 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory11.core71.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory11.shallow71.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory11.data71) (K19LiftedCensus.checked K19RangeInventory11.data71 (by decide) K19RangeInventory11.valid71.2 K19RangeInventory11.valid71.1)
    (Q:=(K19RangeInventory11.shallow71 ++ K19RangeInventory11.outer71).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 17656073682943 (K19OuterWitness.split 17658749517823 (low ctx (by decide +kernel)) (K19OuterWitness.split 17660905517053 (low ctx (by decide +kernel)) (K19OuterWitness.split 35586398636287 (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (K19OuterWitness.split 70915261988863 (K19OuterWitness.split 274536251129311 (low ctx (by decide +kernel)) (K19OuterWitness.split 1134333765091327 (low ctx (by decide +kernel)) (K19OuterWitness.split 1357949514697693 (low ctx (by decide +kernel)) (low ctx (by decide +kernel))))) (high ctx (by decide +kernel)))) (K19OuterWitness.split 35737357524991 (K19OuterWitness.split 70915261988863 (K19OuterWitness.split 274536251129311 (low ctx (by decide +kernel)) (K19OuterWitness.split 1134333765091327 (low ctx (by decide +kernel)) (clash ctx 32887 1134333765091327 35586398636287 (by decide +kernel) (by decide +kernel)))) (clash ctx 16447 70915261988863 35586398636287 (by decide +kernel) (by decide +kernel))) (high ctx (by decide +kernel)))))) (K19OuterWitness.split 17658749517823 (K19OuterWitness.split 17660905517053 (low ctx (by decide +kernel)) (K19OuterWitness.split 35586398636287 (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (K19OuterWitness.split 70915261988863 (K19OuterWitness.split 274536251129311 (low ctx (by decide +kernel)) (K19OuterWitness.split 1134333765091327 (low ctx (by decide +kernel)) (clash ctx 32887 1134333765091327 17656073682943 (by decide +kernel) (by decide +kernel)))) (high ctx (by decide +kernel)))) (clash ctx 32887 35586398636287 17656073682943 (by decide +kernel) (by decide +kernel)))) (K19OuterWitness.split 17660905517053 (K19OuterWitness.split 35586398636287 (K19OuterWitness.split 35737357524991 (low ctx (by decide +kernel)) (K19OuterWitness.split 70915261988863 (K19OuterWitness.split 274536251129311 (low ctx (by decide +kernel)) (K19OuterWitness.split 1134333765091327 (low ctx (by decide +kernel)) (clash ctx 32887 1134333765091327 17656073682943 (by decide +kernel) (by decide +kernel)))) (high ctx (by decide +kernel)))) (clash ctx 32887 35586398636287 17656073682943 (by decide +kernel) (by decide +kernel))) (high ctx (by decide +kernel)))))
#print axioms state23
theorem state24 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory12.core72.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory12.shallow72.toFinset)
    (window : ((91004486417743535218817532631:ℚ)/2^96) < massOf F ∧ massOf F < ((91004486417743535218817663704:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory12.data72) (K19LiftedCensus.checked K19RangeInventory12.data72 (by decide) K19RangeInventory12.valid72.2 K19RangeInventory12.valid72.1)
    (Q:=(K19RangeInventory12.shallow72 ++ K19RangeInventory12.outer72).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (K19OuterWitness.split 964729202881 (low ctx (by decide +kernel)) (clash ctx 228223 964729202881 964727833543 (by decide +kernel) (by decide +kernel)))
#print axioms state24
theorem state25 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory12.core73.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory12.shallow73.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory12.data73) (K19LiftedCensus.checked K19RangeInventory12.data73 (by decide) K19RangeInventory12.valid73.2 K19RangeInventory12.valid73.1)
    (Q:=(K19RangeInventory12.shallow73 ++ K19RangeInventory12.outer73).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state25
theorem state26 {P F : Finset ℕ} {a e : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (side : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (forced : K19RangeInventory12.core74.toFinset ⊆ F.filter (·≤10000000000000)) (possible : F.filter (·≤10000000000000) ⊆ K19RangeInventory12.shallow74.toFinset)
    (window : ((137951478712214506895491128404:ℚ)/2^96) < massOf F ∧ massOf F < ((137951478712214506895491259477:ℚ)/2^96)) : False := by
  apply K19SideCertificate.exclude_between (K19LiftedCensus.lift K19RangeInventory12.data74) (K19LiftedCensus.checked K19RangeInventory12.data74 (by decide) K19RangeInventory12.valid74.2 K19RangeInventory12.valid74.1)
    (Q:=(K19RangeInventory12.shallow74 ++ K19RangeInventory12.outer74).toFinset) (by decide) (by decide) smooth_10000000000000000 pr bal side closed forced possible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) window
  intro ctx
  exact (low ctx (by decide +kernel))
#print axioms state26
end K19RangePhysical433777
