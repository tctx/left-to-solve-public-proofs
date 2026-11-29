import MixedCyclotomicPhase

/-! Pairing adjacent mixed divisor labels supplies a uniformly nontrivial
mod-11 source even when both contain only 2/3-mod-5 prime factors. -/
namespace MixedCyclotomicPhase
open MixedCyclotomicTower MixedCyclotomicSignature

private theorem movesPhase : ∀c q : Fin 5,c≠0 → allowed q → c*weight q≠c := by decide +kernel

theorem at_least_one {qs F G a q} (mixed : Mixed qs) (old : Chain qs F)
    (newFactor : allowed (i5 q)) (quot : Quotient q F G) (unit : i5 a≠0) :
    i11 (F a)≠1 ∨ i11 (G a)≠1 := by
  by_cases one : i11 (F a)=1
  · apply Or.inr
    intro both
    have h := exact_exception mixed old unit
    have j := exact_exception (.more newFactor mixed) (.step old quot) unit
    have eq := (j.1.mp both).symm.trans (h.1.mp one)
    exact movesPhase (phase qs) _ h.2 newFactor eq
  · exact Or.inl one

#print axioms at_least_one
end MixedCyclotomicPhase
