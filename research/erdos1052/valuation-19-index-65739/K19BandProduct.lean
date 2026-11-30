import K19MantissaCalibration
import JointIndexFilter

/-! Combine certified enclosures of two powers using only short integer
endpoints. This permits one table of low digits and one of high digits. -/
namespace Mantissa257
def product (s : ℕ) (x y : Band) : Band :=
  let k : ℕ := if 2*s*s ≤ x.lo*y.lo then 1 else 0
  let den := s*2^k
  ⟨x.lo*y.lo/den,x.hi*y.hi/den+1,x.shift+y.shift+k⟩

theorem product_contains {s a b : ℕ} {x y : Band} (hs : 0<s)
    (hx : contains s a x) (hy : contains s b y) : contains s (a+b) (product s x y) := by
  let k : ℕ := if 2*s*s ≤ x.lo*y.lo then 1 else 0
  let den := s*2^k
  have hd : 0<den := Nat.mul_pos hs (Nat.pow_pos (by decide))
  have lo := Nat.mul_le_mul hx.1 hy.1
  have hi := Nat.mul_le_mul hx.2 hy.2
  have down := Nat.div_mul_le_self (x.lo*y.lo) den
  have up := (Nat.lt_mul_div_succ (x.hi*y.hi) hd).le
  change (x.lo*y.lo/den)*2^(x.shift+y.shift+k) ≤ 257^(a+b)*s ∧
    257^(a+b)*s ≤ (x.hi*y.hi/den+1)*2^(x.shift+y.shift+k)
  simp only [pow_add]
  constructor
  · apply Nat.le_of_mul_le_mul_right (c:=s) _ hs
    calc
      _ = (x.lo*y.lo/den*den)*(2^x.shift*2^y.shift) := by dsimp [den]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ down
      _ = (x.lo*2^x.shift)*(y.lo*2^y.shift) := by ring
      _ ≤ _ := lo
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_right (c:=s) _ hs
    calc
      _ = (257^a*s)*(257^b*s) := by ring
      _ ≤ _ := hi
      _ = (x.hi*y.hi)*(2^x.shift*2^y.shift) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ up
      _ = _ := by dsimp [den]; ring

theorem ratio_bounds {s d : ℕ} {v : Band} (hs : 0<s) (h : contains s d v)
    (lo : s≤v.lo) (hi : v.hi<2*s) :
    (v.lo:ℚ)/s ≤ JointSearch.ratio d ∧ JointSearch.ratio d ≤ (v.hi:ℚ)/s := by
  unfold JointSearch.ratio
  rw [log2_of_normalized hs h lo hi]
  constructor
  · apply (div_le_div_iff₀ (by exact_mod_cast hs) (by positivity)).2
    exact_mod_cast h.1
  · apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hs)).2
    simpa [mul_comm] using (show ((257^d*s:ℕ):ℚ) ≤ ((v.hi*2^v.shift:ℕ):ℚ) by exact_mod_cast h.2)

#print axioms product_contains
#print axioms ratio_bounds
end Mantissa257
