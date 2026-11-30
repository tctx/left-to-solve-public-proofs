import K19EulerGap

/-! Lower bounds on the actual two support denominators in the normalized windows. -/
namespace K19CrossGap
open Finset

private theorem support_power {b : ℕ} {S U : Finset ℕ} (sub : U⊆S)
    (covers : ∀p∈U, b∣p+1) : b^U.card ∣ numerator S := by
  have dvd := Finset.prod_dvd_prod_of_dvd (s:=U) (fun _ : ℕ=>b) (fun p : ℕ=>p+1) covers
  simp only [Finset.prod_const] at dvd
  exact dvd.trans (Finset.prod_dvd_prod_of_subset U S (fun p : ℕ=>p+1) sub)

theorem both_denominators {M N : Finset ℕ} {d k : ℕ} {δ : ℚ}
    (hd : 0<d) (hk : 0<k)
    (left : ∀p∈M,p.Prime ∧ p≠2 ∧ p≠257)
    (right : ∀p∈N,p.Prime ∧ p≠2)
    (mw : |(∏p∈M,((p:ℚ)+1)/p) - (2:ℚ)^(k+1)/257^d|<δ)
    (nw : |(∏p∈N,((p:ℚ)+1)/p) - (257:ℚ)^d/2^k|<δ) :
    (2:ℚ)^min (k+1) M.card < δ*((denominator M:ℚ)*257^d) ∧
    (257:ℚ)^min d (N.filter (fun p=>257∣p+1)).card < δ*((denominator N:ℚ)*2^k) := by
  constructor
  · refine ordinary_gap (b:=2) (c:=257) (by decide) (by norm_num) hd
        (fun p hp=>⟨(left p hp).1,(left p hp).2.2⟩) ?_ mw
    apply support_power (show M ⊆ M from fun _ h => h)
    intro p hp
    obtain ⟨s,hs⟩ := (left p hp).1.odd_of_ne_two (left p hp).2.1
    exact ⟨s+1,by omega⟩
  · refine ordinary_gap (b:=257) (c:=2) (by decide) (by decide) hk right ?_ nw
    apply support_power (Finset.filter_subset _ _)
    exact fun p hp=>(Finset.mem_filter.mp hp).2

#print axioms both_denominators
end K19CrossGap
