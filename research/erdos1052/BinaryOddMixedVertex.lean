import BinaryEvenRadicalFork
import SingleLeaf255Rigidity
import Mathlib.Algebra.Polynomial.Taylor

/-! Necessary early 257 charge in the one-leaf case of a binary divisor with negative radical sign. -/
namespace BinaryOddMixedNecessary
open Finset LargestChildForest BinaryFibreFactorization ArithmeticFunction Polynomial
open private BinaryEvenRadicalFork.odd_form from BinaryEvenRadicalFork

private theorem unary_data {T : Finset ℕ} {F e : ℕ} (G : Forest T F e) (large : 1<F)
    (one : (T.filter (fun p=>children T p=∅)).card≤1) :
    F∈T ∧ ∀p∈T,(children T p).card≤1 := by
  classical
  have budget := RepeatedBaseElevenFork.roots_and_forks_le_leaves G
  have ne : (factors T F).Nonempty := by
    by_contra wrong
    have prod := G.root_product
    rw [not_nonempty_iff_eq_empty.mp wrong,prod_empty] at prod
    clear * - prod large
    omega
  have pos := card_pos.mpr ne
  obtain ⟨p,roots⟩ := card_eq_one.mp (show (factors T F).card=1 by clear * - pos budget one;omega)
  have hp := (mem_filter.mp (show p∈factors T F by rw [roots];simp)).1
  have eq : F=p := by simpa [roots] using G.root_product
  refine ⟨eq ▸ hp,?_⟩
  intro p pm
  by_contra! fork
  have hits : 0<(T.filter (fun p=>1<(children T p).card)).card :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨pm,fork⟩⟩
  clear * - hits budget pos one
  omega

set_option maxHeartbeats 1000000 in
theorem marked_vertex {T : Finset ℕ} {F e L A K : ℕ} (G : Forest T F e) (size : 8≤L)
    (shape : F=1+2^L*K) (next : K+1=2^L*A) (kp : 0<K)
    (freeK : 257∣K) (div : 257∣A+1) (oddA : Odd A)
    (one : (T.filter (fun p=>children T p=∅)).card≤1) : A∈T := by
  classical
  have large : 1<F := by rw [shape];exact Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) kp)
  obtain ⟨head,width⟩ := unary_data G large one
  have go {p q b : ℕ} (inside : p∈T) (qb : 1<q) (qo : Odd q)
      (eq : p+1=2^b*q) (free : ¬257∣p+1) : q∈T := by
    by_contra notIn
    obtain ⟨r,hr,s,hs,rd,sd,lt⟩ := PrimeIndexFirstBranch.pair_at_exit G inside notIn qb qo eq free
    exact (width p inside).not_gt (one_lt_card.mpr
      ⟨r,mem_filter.mpr ⟨hr,rd⟩,s,mem_filter.mpr ⟨hs,sd⟩,lt.ne⟩)
  have free (j : ℕ) : ¬257∣(1+2^j*K)+1 := by
    have dv : 257∣2^j*K := dvd_mul_of_dvd_right freeK _
    rw [show (1+2^j*K)+1=2^j*K+2 by ring,Nat.dvd_add_right dv]
    decide
  have visit (i : ℕ) (hi : i<L) : 1+2^(L-i)*K∈T := by
    induction i with
    | zero => simpa only [Nat.sub_zero,←shape] using head
    | succ i ih =>
      have pos : 0<L-(i+1) := by clear * - hi;omega
      apply go (p:=1+2^(L-i)*K) (q:=1+2^(L-(i+1))*K) (b:=1) (ih (Nat.lt_of_succ_lt hi))
        (Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) kp))
        (BinaryEvenRadicalFork.odd_form _ K pos) _ (free _)
      rw [show L-i=(L-(i+1))+1 by clear * - hi;omega,pow_succ',pow_one]
      ring
  have before : 1+2*K∈T := by
    simpa only [show L-(L-1)=1 by clear * - size;omega,pow_one] using visit (L-1) (by clear * - size;omega)
  apply go (b:=L+1) before (by clear * - div;omega) oddA _ (by simpa only [pow_one] using free 1)
  calc
    (1+2*K)+1=2*(K+1) := by ring
    _=2^(L+1)*A := by rw [next,pow_succ'];ring

theorem eight_charge {T P : Finset ℕ} {a e c F L A K : ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (five : 5∈P) (nineteen : 19∈P) (sub : T⊆P)
    (G : Forest T F c) (size : 8≤L) (shape : F=1+2^L*K) (next : K+1=2^L*A)
    (kp : 0<K) (freeK : 257∣K) (div : 257∣A+1) (four : A%4=1) (res : A%255=1)
    (one : (T.filter (fun p=>children T p=∅)).card≤1) : 257^8∣A+1 := by
  classical
  have large : 1<F := by rw [shape];exact Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) kp)
  have oddA : Odd A := Nat.odd_iff.mpr (by clear * - four;omega)
  have inside := marked_vertex G size shape next kp freeK div oddA one
  have width := (unary_data G large one).2 A inside
  let U := children T A
  let q := ∏v∈U,v
  have child : q∈P ∨ q=1 := by
    by_cases empty : U=∅
    · right;simp [q,empty]
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      obtain ⟨v,only⟩ := card_eq_one.mp (show U.card=1 by change U.card≤1 at width;clear * - width pos;omega)
      have mem : v∈U := only ▸ mem_singleton_self _
      have eq : q=v := by simp [q,only]
      exact Or.inl (eq ▸ sub (mem_filter.mp mem).1)
  have bLo : 1≤(A+1).factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization
    (Nat.succ_ne_zero _)).mp (by clear * - four;omega)
  have bHi : ¬2≤(A+1).factorization 2 := by
    intro wrong
    have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _) (k:=2)).mpr wrong
    change 4∣A+1 at dv
    clear * - four dv
    omega
  have b : (A+1).factorization 2=1 := by clear * - bLo bHi;omega
  have cycle := (SingleLeaf255.rigid_edge pr balance five nineteen child res (G.shift_product A inside)).2
  rw [b] at cycle
  have cp : 1≤(A+1).factorization 257 := ((by norm_num : Nat.Prime 257).dvd_iff_one_le_factorization
    (Nat.succ_ne_zero _)).mp div
  have bound8 : 8≤(A+1).factorization 257 := by clear * - cycle cp;omega
  exact ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr bound8

#print axioms marked_vertex
#print axioms eight_charge

end BinaryOddMixedNecessary
