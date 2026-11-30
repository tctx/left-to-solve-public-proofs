import PrimeRaySmooth80

/-! Simultaneous lower bounds for the first six 257-smooth unary successors. -/
namespace PrimeRaySmooth80

def floors : List Nat := [1783, 228223, 29212543, 123004904259583, 15744627745226623, 515919961955585982463, 1208925819614629174706177]

theorem prefix_floors (p k j : Nat → Nat) (start : p 0=1783)
    (inc : ∀i, i<6 → p i≤p (i+1))
    (eq : ∀i, i<6 → p (i+1)+1=2^(k i)*257^(j i)*p i)
    (hp : ∀i, i<6 → PrimeRay1783Cut.NoFactor (p (i+1))) :
    228223≤p 1 ∧ 29212543≤p 2 ∧ 123004904259583≤p 3 ∧ 15744627745226623≤p 4 ∧ 515919961955585982463≤p 5 ∧ 1208925819614629174706177≤p 6 := by
  have c0 (_ : p 0≤2^80) : p 0∈layer0 := by simp [layer0,start]
  have c1 (h : p 1≤2^80) : p 1∈layer1 :=
    advance0 (c0 (Nat.le_trans (inc 0 (by decide)) h)) (eq 0 (by decide)) h (hp 0 (by decide))
  have c2 (h : p 2≤2^80) : p 2∈layer2 :=
    advance1 (c1 (Nat.le_trans (inc 1 (by decide)) h)) (eq 1 (by decide)) h (hp 1 (by decide))
  have c3 (h : p 3≤2^80) : p 3∈layer3 :=
    advance2 (c2 (Nat.le_trans (inc 2 (by decide)) h)) (eq 2 (by decide)) h (hp 2 (by decide))
  have c4 (h : p 4≤2^80) : p 4∈layer4 :=
    advance3 (c3 (Nat.le_trans (inc 3 (by decide)) h)) (eq 3 (by decide)) h (hp 3 (by decide))
  have c5 (h : p 5≤2^80) : p 5∈layer5 :=
    advance4 (c4 (Nat.le_trans (inc 4 (by decide)) h)) (eq 4 (by decide)) h (hp 4 (by decide))
  have c6 (h : p 6≤2^80) : p 6∈layer6 :=
    advance5 (c5 (Nat.le_trans (inc 5 (by decide)) h)) (eq 5 (by decide)) h (hp 5 (by decide))
  have b1 : 228223≤p 1 := by
    by_cases low : p 1≤2^80
    · have h := c1 low
      have floor : ∀x∈layer1, 228223≤x := by decide +kernel
      exact floor _ h
    · omega
  have b2 : 29212543≤p 2 := by
    by_cases low : p 2≤2^80
    · have h := c2 low
      have floor : ∀x∈layer2, 29212543≤x := by decide +kernel
      exact floor _ h
    · omega
  have b3 : 123004904259583≤p 3 := by
    by_cases low : p 3≤2^80
    · have h := c3 low
      have floor : ∀x∈layer3, 123004904259583≤x := by decide +kernel
      exact floor _ h
    · omega
  have b4 : 15744627745226623≤p 4 := by
    by_cases low : p 4≤2^80
    · have h := c4 low
      have floor : ∀x∈layer4, 15744627745226623≤x := by decide +kernel
      exact floor _ h
    · omega
  have b5 : 515919961955585982463≤p 5 := by
    by_cases low : p 5≤2^80
    · have h := c5 low
      have floor : ∀x∈layer5, 515919961955585982463≤x := by decide +kernel
      exact floor _ h
    · omega
  have b6 : 1208925819614629174706177≤p 6 := by
    by_cases low : p 6≤2^80
    · have h := c6 low
      exact False.elim (List.not_mem_nil h)
    · omega
  exact ⟨b1,b2,b3,b4,b5,b6⟩
#print axioms prefix_floors
end PrimeRaySmooth80
