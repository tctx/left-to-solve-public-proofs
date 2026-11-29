import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-! A bounded odd-prime divisor recurs periodically among the binary
prefixes of the rational number 1/M. Far above the origin this forces
a break in every unary segment, independently of the primes on the segment. -/
namespace CeilingUnaryBlock

/-- For odd M>1 this is the ceiling of 2^h/M. -/
def binaryCeil (M h : ℕ) := 2^h / M + 1

theorem small_odd_divisor {M : ℕ} (large : 1<M) :
    ∃ h q : ℕ, q.Prime ∧ q≠2 ∧ q≤2*M ∧ q∣binaryCeil M h := by
  let h := Nat.clog 2 (M*M)
  have Ms : 1<M*M := by nlinarith
  have hp : 0<h := Nat.clog_pos (by decide) Ms
  have lower : M*M ≤ 2^h := Nat.le_pow_clog (by decide) _
  have prev : 2^h.pred < M*M := Nat.pow_pred_clog_lt_self (by decide) Ms
  have upper : 2^h < 2*M*M := by
    have id : h = h.pred+1 := (Nat.succ_pred_eq_of_pos hp).symm
    calc
      2^h = 2^h.pred*2 := by conv_lhs => rw [id,pow_succ]
      _ < _ := by nlinarith
  let C := binaryCeil M h
  have cLow : M<C := by
    change M<2^h / M+1
    have := (Nat.le_div_iff_mul_le (by omega : 0<M)).mpr lower
    omega
  have cHigh : C≤2*M := by
    change 2^h/M+1≤2*M
    have := (Nat.div_lt_iff_lt_mul (by omega : 0<M)).mpr upper
    omega
  have c_le_x : C≤2^h := by
    exact Nat.div_lt_self (pow_pos (by decide) _) large
  have notPow (u : ℕ) : C≠2^u := by
    intro eq
    have exp : u≤h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (eq ▸ c_le_x)
    have dx : C∣2^h := eq ▸ pow_dvd_pow 2 exp
    have pos : 2^h<M*C := Nat.lt_mul_div_succ _ (by omega)
    have cap : M*C≤2^h+M := by
      have hdiv := Nat.mul_div_le (2^h) M
      change M*(2^h / M+1)≤2^h+M
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have gap := Nat.dvd_sub (dvd_mul_left C M) dx
    have := Nat.le_of_dvd (by omega : 0<M*C-2^h) gap
    omega
  by_contra! no
  have only {q : ℕ} (pr : q.Prime) (dv : q∣C) : q=2 := by
    by_contra ne
    exact no h q pr ne ((Nat.le_of_dvd (by omega : 0<C) dv).trans cHigh) dv
  exact notPow _ (Nat.eq_prime_pow_of_unique_prime_dvd (by omega : C≠0) only)

/-- Each interval of 2M² consecutive integer heights contains a prefix
divisible by the same odd prime at most 2M. -/
theorem recurring_small_prime {M : ℕ} (large : 1<M) (oddM : Odd M) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≤2*M ∧
      ∀ lo : ℕ, ∃ h, lo≤h ∧ h<lo+2*M*M ∧ q∣binaryCeil M h := by
  obtain ⟨r,q,pr,ne,small,hit⟩ := small_odd_divisor large
  refine ⟨q,pr,ne,small,?_⟩
  let L := (M*q).totient
  have pos : 0<L := Nat.totient_pos.mpr (Nat.mul_pos (by omega) pr.pos)
  have cap : L≤2*M*M := (Nat.totient_le _).trans (by nlinarith [Nat.mul_le_mul_left M small])
  have co : Nat.Coprime 2 (M*q) := (oddM.mul (pr.eq_two_or_odd'.resolve_left ne)).coprime_two_left
  have unit : 2^L ≡ 1 [MOD M*q] := Nat.ModEq.pow_totient co
  have cut (h : ℕ) : 2^h ≡ 2^(h%L) [MOD M*q] := by
    nth_rw 1 [←Nat.div_add_mod h L]
    rw [pow_add,pow_mul]
    simpa only [one_pow,one_mul] using ((unit.pow (h/L)).mul_right (2^(h%L)))
  have transfer {h : ℕ} (res : h%L=r%L) : q∣binaryCeil M h := by
    have eq : 2^h ≡ 2^r [MOD M*q] := (cut h).trans (res ▸ (cut r).symm)
    have div : 2^h/M ≡ 2^r/M [MOD q] := by
      change 2^h/M%q=2^r/M%q
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self]
      exact congrArg (fun a : ℕ => a/M) eq
    exact ((div.add_right 1).dvd_iff dvd_rfl).mpr hit
  intro lo
  let x := L*(lo/L)+r%L
  have rem : x%L=r%L := by simp [x,Nat.add_mod]
  have dist := Nat.div_add_mod lo L
  have loRem := Nat.mod_lt lo pos
  have rRem := Nat.mod_lt r pos
  by_cases h : lo≤x
  · exact ⟨x,h,by dsimp [x]; omega,transfer rem⟩
  · exact ⟨x+L,by dsimp [x]; omega,by omega,transfer (by simpa using rem)⟩

/-- Every interior integer height between successive path primes is a
dyadic multiple of the lower prime. This general arithmetic version
allows that dyadic multiple to be supplied as C. -/
theorem interpolate {M h k C : ℕ} (hk : 0<k) (hc : 0<C)
    (step : binaryCeil M (h+k)+1 = 2^k*C) : binaryCeil M h=C := by
  let A := 2^(h+k)/M
  have high : A+2=2^k*C := step
  have two : 2≤2^k := by
    change 2^1≤2^k
    exact Nat.pow_le_pow_right (by decide) hk
  have one : C-1+1=C := by omega
  have low : (C-1)*2^k+2^k=2^k*C := by
    calc
      (C-1)*2^k+2^k = (C-1+1)*2^k := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [one,Nat.mul_comm]
  have div : A/2^k=C-1 := Nat.div_eq_of_lt_le (by omega) (by rw [one,Nat.mul_comm]; omega)
  have scale : A/2^k=2^h/M := by
    dsimp [A]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm M, ←Nat.div_div_eq_div_mul,
      pow_add, Nat.mul_div_cancel _ (by omega : 0<2^k)]
  unfold binaryCeil
  omega

/-- A segment all of whose prefixes are primes greater than 2M after
removing powers of two has fewer than 2M² integer heights. -/
theorem span_lt {M lo hi : ℕ} (large : 1<M) (oddM : Odd M)
    (good : ∀ h, lo≤h → h≤hi → ∃ p j : ℕ, p.Prime ∧ 2*M<p ∧ binaryCeil M h=2^j*p) :
    hi<lo+2*M*M := by
  obtain ⟨q,pr,ne,small,recurs⟩ := recurring_small_prime large oddM
  obtain ⟨h,low,high,dv⟩ := recurs lo
  by_contra! bad
  obtain ⟨p,j,pp,big,eq⟩ := good h low (by omega)
  rw [eq] at dv
  rcases pr.dvd_mul.mp dv with two | right
  · exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow two))
  · have := (Nat.prime_dvd_prime_iff_eq pr pp).mp right
    omega

end CeilingUnaryBlock

/-!
# A binary exponent along a path of ordinary factors

If the binary numerator dominates the odd carry, descending through one
ordinary shift preserves a representation with bounded carry. The odd
factor h absorbs both the 257-charge and all sibling primes.
-/
namespace LargestChildCarry

theorem descend {p M D N b h q : ℕ}
    (state : M*p=2^N+D) (edge : p+1=2^b*h*q) (bpos : 0<b)
    (carry : 0<D) (bound : D≤M) (large : 2*M<2^N)
    (oddM : Odd M) (oddH : Odd h) (oddQ : Odd q) :
    ∃ d : ℕ, 0<d ∧ Odd d ∧ d≤M*h ∧ 2^b*d=D+M ∧
      b<N ∧ (M*h)*q=2^(N-b)+d := by
  have total : 2^b*(M*h*q)=2^N+(D+M) := by
    calc
      _ = M*(p+1) := by rw [edge]; ring
      _ = _ := by rw [Nat.mul_add,state]; omega
  have high : b<N := by
    by_contra! low
    have dv : 2^N ∣ 2^b*(M*h*q) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 low) _
    rw [total] at dv
    have rest : 2^N∣D+M := (Nat.dvd_add_right (dvd_refl _)).mp dv
    have := Nat.le_of_dvd (by omega : 0<D+M) rest
    omega
  have eq : 2^N=2^b*2^(N-b) := by rw [←pow_add]; congr 1; omega
  have dv : 2^b∣D+M := by
    have left : 2^b∣2^N := pow_dvd_pow 2 high.le
    exact (Nat.dvd_add_right left).mp (total ▸ dvd_mul_right _ _)
  obtain ⟨d,dd⟩ := dv
  have part : M*h*q=2^(N-b)+d := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<(2:ℕ)) b)
    rw [total,eq,dd,Nat.mul_add]
  have oddSum := (oddM.mul oddH).mul oddQ
  rw [part] at oddSum
  have ev : Even (2^(N-b)) := even_two.pow_of_ne_zero (by omega)
  have od : Odd d := (Nat.odd_add'.mp oddSum).mpr ev
  have tw : 2≤(2:ℕ)^b := by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤b by omega)
  have mid := Nat.mul_le_mul_right d tw
  have posH := oddH.pos
  have hm : M≤M*h := Nat.le_mul_of_pos_right M posH
  exact ⟨d,od.pos,od,by omega,dd.symm,high,part⟩

end LargestChildCarry

/-! Dyadic ceilings between consecutive ordinary primes on an unmarked path. -/
namespace LargestChildIntermediate

theorem ceil_of_carry {M x D q : ℕ} (hm : 0<M) (hd : 0<D) (small : D≤M)
    (eq : M*q=x+D) : x/M+1=q := by
  cases q with
  | zero => simp at eq; omega
  | succ q =>
    have h1 : q≤x/M := (Nat.le_div_iff_mul_le hm).mpr (by nlinarith)
    have h2 : x/M<q+1 := (Nat.div_lt_iff_lt_mul hm).mpr (by nlinarith)
    omega

/-- The interior heights of an edge are powers of two times its lower prime.
The numerator shifts down b binary places and the denominator stays fixed. -/
theorem interior {M n b d q : ℕ} (hm : 0<M) (hd : 0<d)
    (child : M*q=2^n+d) (edgeBound : 2^b*d≤2*M)
    {j : ℕ} (inside : j<b) : 2^(n+j)/M+1=2^j*q := by
  have divPower := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show j+1≤b by omega)
  rw [pow_succ] at divPower
  have bound := Nat.mul_le_mul_right d divPower
  apply ceil_of_carry (D:=2^j*d) hm (by positivity)
  · nlinarith
  · rw [pow_add]
    calc
      M*(2^j*q) = 2^j*(M*q) := by ring
      _ = _ := by rw [child]; ring

/-- A run consists of adjacent high vertices. An edge presents the data
derived from the product balance by the carry descent theorem. -/
inductive Run (M : ℕ) : ℕ → ℕ → Prop
  | vertex {n p D : ℕ} (prime : p.Prime) (large : 2*M<p)
      (positive : 0<D) (small : D≤M) (state : M*p=2^n+D) : Run M n n
  | step {lo n b p q D d : ℕ} (prev : Run M lo n)
      (top : p.Prime) (topLarge : 2*M<p) (pos : 0<D) (small : D≤M)
      (state : M*p=2^(n+b)+D) (bottom : q.Prime) (bottomLarge : 2*M<q)
      (child : M*q=2^n+d) (childPos : 0<d) (edge : 2^b*d=D+M) :
      Run M lo (n+b)

end LargestChildIntermediate

namespace LargestChildPathBound

inductive Path : ℕ → ℕ → Prop
  | terminal : Path 1 1
  | step {p b A q cost : ℕ} (prime : p.Prime) (oddP : Odd p)
      (positive : 0<b) (oddA : Odd A) (edge : p+1=2^b*A*q)
      (tail : Path q cost) : Path p (A*cost)

theorem facts {p cost : ℕ} (path : Path p cost) :
    Odd p ∧ 0<cost ∧ (p=1 ∨ p.Prime) := by
  induction path with
  | terminal => exact ⟨by decide, by decide, Or.inl rfl⟩
  | step prime oddP positive oddA edge tail ih =>
    exact ⟨oddP,Nat.mul_pos oddA.pos ih.2.1,Or.inr prime⟩

theorem twice_le_pow (n : ℕ) : 2*n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      rw [pow_succ]
      omega

theorem big_prime {M p N D H : ℕ} (large : 5≤M) (cap : M≤H) (high : 2*H<N)
    (state : M*p=2^N+D) : 2*M<p ∧ 2*M<2^N := by
  have sq := Nat.mul_self_le_mul_self (twice_le_pow H)
  have powle := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show H+H≤N by omega)
  rw [pow_add] at powle
  have sqcap := Nat.mul_self_le_mul_self cap
  constructor
  · by_contra! hp
    have := Nat.mul_le_mul_left M hp
    nlinarith
  · nlinarith

def Good (M lo hi : ℕ) := ∀ h, lo≤h → h≤hi →
    ∃ p j : ℕ, p.Prime ∧ 2*M<p ∧ CeilingUnaryBlock.binaryCeil M h=2^j*p

theorem follow {p cost : ℕ} (path : Path p cost) {M N D H I T : ℕ}
    (large : 5≤M) (oddM : Odd M) (cap : M*cost≤H)
    (state : M*p=2^N+D) (pos : 0<D) (small : D≤M) (high : 2*H<N)
    (bottom : N≤T) (top : T≤I) (room : 18*(I-T)≤5*M*M)
    (good : Good M N T) : I≤3*H*H := by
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
    have span := CeilingUnaryBlock.span_lt (by omega : 1<M) oddM good
    have linear := Nat.mul_le_mul_right M large
    have spent : 2*(I-(N-b))≤5*M*M := by
      have split : I-(N-b)=(I-T)+(T-N)+b := by omega
      rw [split]
      nlinarith [show T-N<2*M*M by omega]
    by_cases low : N-b≤2*H
    · have split : I=(I-(N-b))+(N-b) := by omega
      have sq := Nat.mul_self_le_mul_self bounded
      have lin := Nat.mul_le_mul_right H (large.trans bounded)
      nlinarith
    have high' : 2*H<N-b := by omega
    have large' := large.trans grows
    have qb := (big_prime large' limit high' child).1
    have primeQ : q.Prime := f.2.2.resolve_left (by omega)
    have atChild : CeilingUnaryBlock.binaryCeil (M*A) (N-b)=q :=
      LargestChildIntermediate.ceil_of_carry (by omega) dp ds child
    by_cases one : A=1
    · subst A
      simp only [Nat.mul_one] at child ds qb atChild
      apply ih large oddM (by simpa using cap') child dp ds high' (by omega : N-b≤T) top room
      intro h lo hi
      by_cases upper : N≤h
      · exact good h upper hi
      have between : h-(N-b)<b := by omega
      have v := LargestChildIntermediate.interior (by omega : 0<M) dp child
        (show 2^b*d≤2*M by omega) between
      exact ⟨q,h-(N-b),primeQ,qb,by simpa [CeilingUnaryBlock.binaryCeil, show (N-b)+(h-(N-b))=h by omega] using v⟩
    · have trip : 3≤A := by obtain ⟨k,hk⟩ := oddA; omega
      have jump := Nat.mul_le_mul_left M trip
      have sq := Nat.mul_self_le_mul_self jump
      apply ih large' (oddM.mul oddA) cap' child dp ds high' (le_refl _) (by omega) (by nlinarith)
      intro h lo hi
      obtain rfl := le_antisymm hi lo
      exact ⟨q,0,primeQ,qb,by simpa using atChild⟩

theorem root_bound {p cost M N H : ℕ} (path : Path p cost) (prime : p.Prime)
    (large : 5≤M) (oddM : Odd M) (cap : M*cost≤H) (initial : M*p=2^N+1) :
    N≤3*H*H := by
  have limit := (Nat.le_mul_of_pos_right M (facts path).2.1).trans cap
  by_cases low : N≤2*H
  · nlinarith [Nat.mul_le_mul_right H (large.trans limit)]
  have big := (big_prime large limit (by omega) initial).1
  apply follow path large oddM cap initial (by decide) (by omega) (by omega)
    (le_refl N) (le_refl N) (by simp)
  intro h lo hi
  obtain rfl := le_antisymm hi lo
  exact ⟨p,0,prime,big,by simpa [CeilingUnaryBlock.binaryCeil] using
    LargestChildIntermediate.ceil_of_carry (by omega : 0<M) (by decide : 0<1) (by omega : 1≤M) initial⟩

#print axioms root_bound
end LargestChildPathBound
