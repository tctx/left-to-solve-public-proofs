import LargestChildPathBound
import Mathlib.Tactic.NormNum.Prime
set_option maxRecDepth 8192

namespace Fixed257LinearArithmetic
open LargestChildPathBound

/-- Every eligible divisor of the full path multiplier has a recurring
ceiling divisible by 257, with return time at most sixteen times the divisor. -/
def Hits (L : ℕ) := ∀ M, M∣L → 257∣M → ∀ lo, ∃ h, lo≤h ∧ h<lo+16*M ∧
    257∣CeilingUnaryBlock.binaryCeil M h

theorem follow {p cost : ℕ} (path : Path p cost) {M N D H I T : ℕ}
    (large : 5≤M) (oddM : Odd M) (cap : M*cost≤H)
    (state : M*p=2^N+D) (pos : 0<D) (small : D≤M) (high : 2*H<N)
    (bottom : N≤T) (top : T≤I) (room : I-T≤9*M)
    (seven : 257∣M) (hits : Hits (M*cost)) (good : Good M N T) : I≤28*H := by
  induction path generalizing M N D T with
  | terminal =>
    simp only [Nat.mul_one] at cap state
    have := twice_le_pow N
    omega
  | @step p b A q cost prime oddP positive oddA edge tail ih =>
    have f := facts tail
    have cap' : (M*A)*cost≤H := by simpa [Nat.mul_assoc] using cap
    have limit : M*A≤H := (Nat.le_mul_of_pos_right _ f.2.1).trans cap'
    have grows : M≤M*A := Nat.le_mul_of_pos_right _ oddA.pos
    have bounded := grows.trans limit
    obtain ⟨_,big⟩ := big_prime large bounded high state
    obtain ⟨d,dp,_,ds,rel,bN,child⟩ :=
      LargestChildCarry.descend state edge positive pos small big oddM oddA f.1
    have bnd : b≤M := by
      have pwr := Nat.le_mul_of_pos_right (2^b) dp
      have lin := twice_le_pow b
      omega
    have mpos : 0<M := by omega
    have m257 := Nat.le_of_dvd mpos seven
    obtain ⟨x,xlo,xd,xdv⟩ := hits M (by exact dvd_mul_right M _) seven N
    have span : T<N+16*M := by
      by_contra! no
      obtain ⟨v,j,pv,vbig,xeq⟩ := good x xlo (by omega)
      rw [xeq] at xdv
      rcases (show Nat.Prime 257 by norm_num).dvd_mul.mp xdv with two | vp
      · have impossible := (show Nat.Prime 257 by norm_num).dvd_of_dvd_pow two
        norm_num at impossible
      · have same := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) pv).mp vp
        omega
    have spent : I-(N-b)≤26*M := by omega
    by_cases low : N-b≤2*H
    · omega
    have high' : 2*H<N-b := by omega
    have large' := large.trans grows
    have qb := (big_prime large' limit high' child).1
    have primeQ : q.Prime := f.2.2.resolve_left (by omega)
    have atChild : CeilingUnaryBlock.binaryCeil (M*A) (N-b)=q :=
      LargestChildIntermediate.ceil_of_carry (by omega) dp ds child
    by_cases one : A=1
    · subst A
      simp only [Nat.mul_one] at child ds qb atChild
      apply ih large oddM (by simpa using cap') child dp ds high' (by omega : N-b≤T) top room seven (by simpa using hits)
      intro h lo hi
      by_cases upper : N≤h
      · exact good h upper hi
      have between : h-(N-b)<b := by omega
      have v := LargestChildIntermediate.interior (by omega : 0<M) dp child
        (show 2^b*d≤2*M by omega) between
      exact ⟨q,h-(N-b),primeQ,qb,by simpa [CeilingUnaryBlock.binaryCeil, show (N-b)+(h-(N-b))=h by omega] using v⟩
    · have trip : 3≤A := by obtain ⟨k,hk⟩ := oddA; omega
      have jump := Nat.mul_le_mul_left M trip
      apply ih large' (oddM.mul oddA) cap' child dp ds high' (le_refl _) (by omega) (by nlinarith) (dvd_mul_of_dvd_left seven _) (by simpa [Nat.mul_assoc] using hits)
      intro h lo hi
      obtain rfl := le_antisymm hi lo
      exact ⟨q,0,primeQ,qb,by simpa using atChild⟩

theorem root_bound {p cost M N H : ℕ} (path : Path p cost) (prime : p.Prime)
    (large : 5≤M) (oddM : Odd M) (cap : M*cost≤H) (initial : M*p=2^N+1) (seven : 257∣M) (hits : Hits (M*cost)) :
    N≤28*H := by
  have limit := (Nat.le_mul_of_pos_right M (facts path).2.1).trans cap
  by_cases low : N≤2*H
  · omega
  have big := (big_prime large limit (by omega) initial).1
  apply follow path large oddM cap initial (by decide) (by omega) (by omega)
    (le_refl N) (le_refl N) (by simp) seven hits
  intro h lo hi
  obtain rfl := le_antisymm hi lo
  exact ⟨p,0,prime,big,by simpa [CeilingUnaryBlock.binaryCeil] using
    LargestChildIntermediate.ceil_of_carry (by omega : 0<M) (by decide : 0<1) (by omega : 1≤M) initial⟩

#print axioms root_bound
end Fixed257LinearArithmetic
