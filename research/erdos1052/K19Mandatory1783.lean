import K19MandatoryBridge
import K19MandatoryLookup

/-! On the 1783 branch, the four compulsory groups are
`{3,5,19}`, `{7,223,1783}`, `{31,991}`, and `{4111}`.
If these groups fit on the two sides of the fixed radius Euler bounds,
then the normalized index lies in the explicit 3,185-entry list.
For every positive index at most 524,288, the ratio also stays
strictly inside the two dyadic endpoints by more than 2⁻⁸⁰. -/
namespace K19Mandatory
open JointSearch

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem candidates_increasing : candidates.IsChain (·<·) := by decide +kernel

theorem candidates_card : candidates.toFinset.card=3185 := by
  have pw : candidates.Pairwise (·<·) := List.isChain_iff_pairwise.mp candidates_increasing
  have nd : candidates.Nodup := pw.imp (fun h=>Nat.ne_of_lt h)
  simpa only [List.toFinset_card_of_nodup nd] using candidates_size

theorem interior {d : Nat} (pos : 0<d) (hi : d≤524288) :
    1+(1:ℚ)/2^80 < ratio d ∧ ratio d < 2-(1:ℚ)/2^80 := by
  have reg := (output pos hi).1
  have box := calibrated reg
  let v := iter d ⟨scale,scale⟩
  change regular v=true at reg
  change (v.lo:ℚ)/scale ≤ ratio d ∧ ratio d ≤ (v.hi:ℚ)/scale at box
  rw [regular_iff] at reg
  have low : scale+1≤v.lo := reg.1.1
  have high : v.hi≤2*scale-1 := by omega
  have scpos : (0:ℚ)<scale := by decide
  have lowQ : ((scale+1:Nat):ℚ) ≤ v.lo := by exact_mod_cast low
  have highQ : (v.hi:ℚ) ≤ ((2*scale-1:Nat):ℚ) := by exact_mod_cast high
  constructor
  · apply lt_of_lt_of_le _ box.1
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right lowQ scpos.le)
    norm_num [scale]
  · apply lt_of_le_of_lt box.2
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right highQ scpos.le)
    norm_num [scale]

theorem atIndex_bounds {d : Nat} (pos : 0<d) (hi : d≤524288) :
    ((atIndex d).lo:ℚ)/scale ≤ ratio d ∧ ratio d ≤ ((atIndex d).hi:ℚ)/scale := by
  rw [atIndex_eq hi]
  exact calibrated (output pos hi).1

theorem plausible_mem {d : Nat} (pos : 0<d) (hi : d≤524288)
    (ok : plausible (rowMasses groups) d=true) : d∈candidates := by
  obtain ⟨reg,screen⟩ := output pos hi
  obtain ⟨p,mem,pass⟩ := List.any_eq_true.mp ok
  exact screen (accept_of_ratio (lo:=(iter d ⟨scale,scale⟩).lo) (hi:=(iter d ⟨scale,scale⟩).hi) reg (calibrated reg) p mem (of_decide_eq_true pass))

theorem assignment_mem {d : Nat} (pos : 0<d) (hi : d≤524288)
    {X : Bool→Finset Nat}
    (assigned : ∀g∈groups,∃s,∀p∈g,p∈X s)
    (left : euler (X false)<ratio d+radius) (right : euler (X true)<2/ratio d+radius) :
    d∈candidates :=
  plausible_mem pos hi (plausible_of_assignment groups rfl assigned left right)

#print axioms candidates_card
#print axioms atIndex_bounds
#print axioms interior
#print axioms assignment_mem
end K19Mandatory
