import K19BandProduct

/-! Evaluate a certified normalized interval in logarithmically many products
using the binary expansion of the exponent. -/
namespace Mantissa257

def initial (s : ℕ) : Band := ⟨s,s,0⟩
def binaryBand (s : ℕ) : ℕ → ℕ → Band
  | 0, _ => initial s
  | n+1,d =>
    let w := binaryBand s n (d/2)
    let z := product s w w
    if d%2=0 then z else product s z (step s (initial s))

theorem binaryBand_contains {s : ℕ} (hs : 0<s) (n d : ℕ) (hd : d<2^n) :
    contains s d (binaryBand s n d) := by
  have init : contains s 0 (initial s) := by simp [contains,initial]
  induction n generalizing d with
  | zero =>
    have : d=0 := by simpa using hd
    subst d
    exact init
  | succ n ih =>
    rw [pow_succ] at hd
    have half := ih (d/2) (by omega)
    have both := product_contains hs half half
    unfold binaryBand
    split
    next even => simpa only [show d/2+d/2=d by omega] using both
    next odd =>
      simpa only [show d/2+d/2+1=d by omega] using product_contains hs both (step_contains init)

def exactBand (d : ℕ) := binaryBand (2^160) 20 d

theorem exact_ratio {d : ℕ} (hd : d<2^20) (regular : 2^160≤(exactBand d).lo ∧
    (exactBand d).hi<2*2^160) :
    ((exactBand d).lo:ℚ)/(2^160:ℕ)≤JointSearch.ratio d ∧
    JointSearch.ratio d≤((exactBand d).hi:ℚ)/(2^160:ℕ) :=
  ratio_bounds (by positivity) (binaryBand_contains (by positivity) _ _ hd) regular.1 regular.2

#print axioms exact_ratio
end Mantissa257
