import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

/-! Outward integer intervals for powers of 257 with a shared dyadic denominator.
Each step uses only the two short endpoints when computing its successor. -/
namespace Mantissa257

structure Band where
  lo : ℕ
  hi : ℕ
  shift : ℕ
deriving DecidableEq, Repr

def contains (scale d : ℕ) (v : Band) : Prop :=
  v.lo * 2^v.shift ≤ 257^d * scale ∧ 257^d * scale ≤ v.hi * 2^v.shift

def step (scale : ℕ) (v : Band) : Band :=
  let k := if v.lo * 257 ≥ 512 * scale then 9 else 8
  ⟨v.lo * 257 / 2^k, v.hi * 257 / 2^k + 1, v.shift + k⟩

theorem step_contains {scale d : ℕ} {v : Band} (h : contains scale d v) :
    contains scale (d+1) (step scale v) := by
  let k := if v.lo * 257 ≥ 512 * scale then 9 else 8
  have pos : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  have left := Nat.div_mul_le_self (v.lo*257) (2^k)
  have right := (Nat.lt_mul_div_succ (v.hi*257) pos).le
  change v.lo*257/2^k * 2^(v.shift+k) ≤ 257^(d+1)*scale ∧
    257^(d+1)*scale ≤ (v.hi*257/2^k+1) * 2^(v.shift+k)
  rw [pow_add,pow_succ]
  constructor
  · calc
      _ = (v.lo*257/2^k * 2^k) * 2^v.shift := by ring
      _ ≤ (v.lo*257)*2^v.shift := Nat.mul_le_mul_right _ left
      _ = (v.lo*2^v.shift)*257 := by ring
      _ ≤ (257^d*scale)*257 := Nat.mul_le_mul_right _ h.1
      _ = _ := by ring
  · calc
      _ = (257^d*scale)*257 := by ring
      _ ≤ (v.hi*2^v.shift)*257 := Nat.mul_le_mul_right _ h.2
      _ = (v.hi*257)*2^v.shift := by ring
      _ ≤ (2^k*(v.hi*257/2^k+1))*2^v.shift := Nat.mul_le_mul_right _ right
      _ = _ := by ring

def scan (scale : ℕ) : ℕ → Band
  | 0 => ⟨scale,scale,0⟩
  | d+1 => step scale (scan scale d)

theorem scan_contains (scale d : ℕ) : contains scale d (scan scale d) := by
  induction d with
  | zero => simp [scan,contains]
  | succ d ih => exact step_contains ih

#print axioms scan_contains
end Mantissa257
