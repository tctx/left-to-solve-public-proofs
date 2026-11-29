import WideThreePotential
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Logic.Relation

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

private theorem residue_factor (w : ℕ) : w%3=2 → ∃ p : ℕ, p.Prime ∧ p∣w ∧ p%3=2 := by
  induction w using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a prime ih =>
    intro rem
    by_cases hp : p%3=2
    · exact ⟨p,prime,dvd_mul_right _ _,hp⟩
    have ha : a%3=2 := by
      by_contra hn
      have small := Nat.mul_le_mul (show p%3≤1 by omega) (show a%3≤1 by omega)
      rw [Nat.mul_mod] at rem
      omega
    obtain ⟨q,hq,dq,rq⟩ := ih ha
    exact ⟨q,hq,dvd_mul_of_dvd_right dq _,rq⟩


namespace Fixed257Width
open Finset
/-- Among all unmarked ordinary primes 3 modulo 8 at most one occurs
in each residue class modulo 3. -/
theorem distinct_residues {P : Finset ℕ} (pr : ∀ p∈P,p.Prime)
    (closed : ∀ r,r.Prime → r≠2 → r≠257 → ∀ p∈P,r∣p+1 → r∈P)
    (owned : ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q) :
    (P.filter (fun p => p%8=3 ∧ ¬257∣p+1)).card ≤ 3 := by
  let U := P.filter (fun p => p%8=3 ∧ ¬257∣p+1)
  have single (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P)
      (rp : p%3=2) (rq : q%3=2) : p=q := by
    have d : 3∣p+1 := by omega
    exact owned 3 (closed 3 (by decide) (by decide) (by decide) p hp d)
      p hp q hq d (by omega)
  have witness (p : ℕ) (hp : p∈U) (rp : p%3=1) : ∃ r∈P, r%3=2 ∧ r∣p+1 := by
    obtain ⟨mem,r8,no⟩ := mem_filter.mp hp
    let w := (p+1)/4
    have eq : p+1=4*w := by dsimp [w]; omega
    obtain ⟨r,prime,dv,r3⟩ := residue_factor w (by dsimp [w]; omega)
    have d : r∣p+1 := eq ▸ dvd_mul_of_dvd_right dv 4
    have odd : r≠2 := by rintro rfl; dsimp [w] at dv; omega
    have nr : r≠257 := fun h => no (h ▸ d)
    exact ⟨r,closed r prime odd nr p mem d,r3,d⟩
  change U.card ≤ 3
  calc
    U.card ≤ (range 3).card := by
      apply card_le_card_of_injOn (fun p : ℕ => p%3)
      · intro p _
        exact mem_range.mpr (Nat.mod_lt _ (by decide))
      · intro p hp q hq eq
        have pP := (mem_filter.mp hp).1
        have qP := (mem_filter.mp hq).1
        change p%3=q%3 at eq
        by_cases zero : p%3=0
        · have a := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (pr p pP)).mp
              (show 3∣p by omega)
          have b := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (pr q qP)).mp
              (show 3∣q by omega)
          omega
        by_cases one : p%3=1
        · obtain ⟨r,hr,rr,dr⟩ := witness p hp one
          obtain ⟨t,ht,rt,dt⟩ := witness q hq (by omega)
          have id := single r hr t ht rr rt
          subst t
          exact owned r hr p pP q qP dr dt
        exact single p pP q qP (by omega) (by omega)
    _ = 3 := card_range _
#print axioms distinct_residues
end Fixed257Width

/-!
# Effective cutoffs from the binary ordinary-prime graph

The disjoint-child count and the Fermat bound for uninterrupted Cunningham
paths adapt @physbuzz's public Erdős 1052 reduction
R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3, which credits the earlier
prime-factor ownership and charge identities. Here the distinguished
odd prime is a parameter. Compressing each full path's Euler product
removes the earlier pointwise bound on dyadic valuations. The first
namespace gives an independent symbolic obstruction for a single
generalized path on the repeated-257 allocation.
-/

namespace NoSingleBinaryPath

set_option maxHeartbeats 1600000 in
/-- The exact balance and the maximum possible mass of one generalized
binary path force 257^j-2^k to be 1 or 257; both cases are impossible. -/
theorem impossible {j k : ℕ} (hj : 2≤j) (hk : 9≤k) (lower : 2^k<257^j)
    (gap : 2*(257^j-2^k)*(257^(j-1)-1) ≤ 257^(j-1)+2*2^k) : False := by
  let t := 257^(j-1)
  let D := 2^k
  let delta := 257^j-D
  have t257 : 257≤t := by
    change 257^1≤257^(j-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pack : 257^j=257*t := by
    change 257^j=257*257^(j-1)
    conv_lhs => rw [show j=(j-1)+1 by omega,pow_succ]
    ac_rfl
  have positive : 0<delta := by dsimp [delta,D];omega
  have sum : D+delta=257^j := by dsimp [delta,D];omega
  change 2*delta*(t-1)≤t+2*D at gap
  have small : delta<513 := by
    by_contra! large
    have h := Nat.mul_le_mul_right (t-1) (show 2*513≤2*delta by omega)
    omega
  have rA : (257^j)%256=1 := by
    simpa [Nat.ModEq] using (show 257≡1 [MOD 256] by decide).pow j
  have dbig : 512∣D := by
    change 2^9∣2^k
    exact pow_dvd_pow 2 hk
  have rD := Nat.mod_eq_zero_of_dvd ((show 256∣512 by decide).trans dbig)
  have cases : delta=1 ∨ delta=257 := by omega
  have only_two (q : ℕ) (pr : q.Prime) (ne : q≠2) : ¬q∣D := by
    intro h
    exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))
  have modGap (n c : ℕ) (hc : delta=c) (hr : 257^j≡c [MOD n]) : n∣D := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel' c
    have rel : D+c=257^j := hc ▸ sum
    rw [rel,zero_add]
    exact hr
  rcases cases with smallDiff | bigDiff
  · rcases Nat.even_or_odd j with ⟨i,hi⟩|⟨i,hi⟩
    · have r : 257^j≡1 [MOD 3] := by
        rw [hi,←two_mul,pow_mul]
        simpa using (show 257^2≡1 [MOD 3] by decide).pow i
      exact only_two 3 (by decide) (by decide) (modGap 3 1 smallDiff r)
    · have r : 257^j≡257 [MOD 512] := by
        rw [hi,pow_succ,pow_mul]
        have h := ((show 257^2≡1 [MOD 512] by decide).pow i).mul_right 257
        simpa using h
      have rel : D+1=257^j := smallDiff ▸ sum
      have h := (Nat.modEq_zero_iff_dvd.mpr dbig).add_right 1
      rw [rel,zero_add] at h
      exact (by decide : ¬1≡257 [MOD 512]) (h.symm.trans r)
  · have dv : 257∣257^j := dvd_pow_self 257 (by omega)
    have r := (Nat.modEq_zero_iff_dvd.mpr dv).trans (show 0≡257 [MOD 257] by decide)
    exact only_two 257 (by set_option maxRecDepth 16384 in decide) (by decide) (modGap 257 257 bigDiff r)

#print axioms impossible

/-- The convenient rational form of the one-path obstruction. The first
factor bounds the binary seed, the second bounds the compressed path. -/
theorem impossible_of_mass {j k : ℕ} (hj : 2≤j) (hk : 9≤k) (lower : 2^k<257^j)
    (mass : (257:ℚ)^j/2^k ≤ (1+1/(2*2^k))*(1+1/((257:ℚ)^(j-1)-1))) : False := by
  have nt : 257≤257^(j-1) := by
    change 257^1≤257^(j-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have qt : (257:ℚ)≤257^(j-1) := by exact_mod_cast nt
  have yp : 0<(257:ℚ)^(j-1)-1 := by linarith
  have dp : 0<(2:ℚ)^k := by positivity
  field_simp at mass
  apply impossible hj hk lower
  have core : ((2*(257^j-2^k)*(257^(j-1)-1):ℕ):ℚ) ≤ ((257^(j-1)+2*2^k:ℕ):ℚ) := by
    push_cast [Nat.cast_sub lower.le, Nat.cast_sub (show 1≤257^(j-1) by omega)]
    nlinarith only [mass]
  exact_mod_cast core

#print axioms impossible_of_mass

def euler : List ℕ → ℚ
  | [] => 1
  | p::ps => (((p:ℚ)+1)/p)*euler ps

def grows : List ℕ → Prop
  | [] => True
  | [_] => True
  | p::q::ps => 2*p≤q+1 ∧ grows (q::ps)

/-- Path Euler mass telescopes under the inequality p_(i+1) ≥ 2p_i−1.
Generalized prime paths satisfy it even with arbitrarily large exponents. -/
theorem path_upper (b : ℕ) (ps : List ℕ) (base : 2≤b) (shape : grows (b::ps)) :
    euler (b::ps) ≤ ((b:ℚ)+1)/((b:ℚ)-1) := by
  induction ps generalizing b with
  | nil =>
    have bq : (2:ℚ)≤b := by exact_mod_cast base
    have bp : 0<(b:ℚ) := by linarith
    have bm : 0<(b:ℚ)-1 := by linarith
    simp only [euler,mul_one,div_le_div_iff₀ bp bm]
    nlinarith
  | cons q ps ih =>
    have bq : (2:ℚ)≤b := by exact_mod_cast base
    have bp : 0<(b:ℚ) := by linarith
    have bm : 0<(b:ℚ)-1 := by linarith
    have link : 2*b≤q+1 := shape.1
    have qq : 2≤q := by omega
    have qp : (2:ℚ)≤q := by exact_mod_cast qq
    have qm : 0<(q:ℚ)-1 := by linarith
    have linkQ : 2*(b:ℚ)≤q+1 := by exact_mod_cast link
    have tail := ih q qq shape.2
    change (((b:ℚ)+1)/b)*euler (q::ps) ≤ _
    calc
      _ ≤ (((b:ℚ)+1)/b)*(((q:ℚ)+1)/(q-1)) := mul_le_mul_of_nonneg_left tail (by positivity)
      _ ≤ _ := by
        rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos bp qm) bm]
        calc
          _ = ((b:ℚ)+1)*(((q:ℚ)+1)*(b-1)) := by ring
          _ ≤ ((b:ℚ)+1)*(b*(q-1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
          _ = _ := by ring

/-- A single list growing like a generalized path cannot carry a repeat-257
allocation j≥2 once its minimum supplies all j−1 binary 257-shifts. -/
theorem impossible_chain {j k a b : ℕ} (ps : List ℕ)
    (hj : 2≤j) (hk : 9≤k) (ha : k+1≤a) (lower : 2^k<257^j)
    (charge : 2*257^(j-1)≤b+1) (shape : grows (b::ps))
    (balance : (257:ℚ)^j/2^k = (1+1/(2:ℚ)^a)*euler (b::ps)) : False := by
  have nt : 257≤257^(j-1) := by
    change 257^1≤257^(j-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have bmin : 2≤b := by omega
  have bq : (2:ℚ)≤b := by exact_mod_cast bmin
  have bm : 0<(b:ℚ)-1 := by linarith
  have tq : (257:ℚ)≤257^(j-1) := by exact_mod_cast nt
  have tm : 0<(257:ℚ)^(j-1)-1 := by linarith
  have ch : 2*(257:ℚ)^(j-1)≤b+1 := by exact_mod_cast charge
  have fiber := path_upper b ps bmin shape
  have upper : euler (b::ps)≤1+1/((257:ℚ)^(j-1)-1) := by
    apply fiber.trans
    rw [show ((b:ℚ)+1)/(b-1)=1+2/(b-1) by field_simp; ring]
    have frac : (2:ℚ)/(b-1)≤1/((257:ℚ)^(j-1)-1) :=
      (div_le_div_iff₀ bm tm).mpr (by linarith)
    linarith
  have dy : (2:ℚ)*2^k≤2^a := by
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) ha
  have seed : 1+1/(2:ℚ)^a≤1+1/(2*2^k) := by
    linarith [one_div_le_one_div_of_le (by positivity : 0<(2:ℚ)*2^k) dy]
  apply impossible_of_mass hj hk lower
  rw [balance]
  calc
    _ ≤ (1+1/(2:ℚ)^a)*(1+1/((257:ℚ)^(j-1)-1)) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right seed (by positivity)

#print axioms impossible_chain

end NoSingleBinaryPath

namespace FixedWideBinarySlice
open Finset

private theorem chord (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1) (k : ℕ) :
    (1+3*x)^k ≤ 1+((4:ℚ)^k-1)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have powpos : 1 ≤ (4:ℚ)^k := one_le_pow₀ (by norm_num)
    have extra := mul_nonneg (sub_nonneg.mpr powpos) (mul_nonneg lo (sub_nonneg.mpr hi))
    rw [pow_succ,pow_succ]
    have step := mul_le_mul_of_nonneg_right ih (by linarith : 0≤1+3*x)
    nlinarith

def weight (u v : ℕ → ℕ) (r : ℕ) : ℚ := (u r : ℚ) / (v r : ℚ)

private theorem smallest {P : Finset ℕ} (hne : P.Nonempty) {u v : ℕ → ℕ}
    (pos : ∀ q∈P, 0<q) (lo : ∀ q∈P, 1 < weight u v q)
    (hi : ∀ q∈P, weight u v q ≤ 1+3/(q:ℚ))
    {A B : ℕ} (bpos : 0<B)
    (eq : (B:ℚ)*(∏ r∈P, weight u v r)=A) : P.min' hne ≤ B*4^P.card := by
  let p := P.min' hne
  have hp := P.min'_mem hne
  have ppos : 0<(p:ℚ) := by exact_mod_cast pos p hp
  have pone : 1≤(p:ℚ) := by exact_mod_cast pos p hp
  have gt : 1 < ∏ r∈P, weight u v r := by
    have sub : ({p}:Finset ℕ) ⊆ P := singleton_subset_iff.mpr hp
    have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=weight u v) sub
      (fun r _ => by unfold weight; positivity) (fun r hr _ => (lo r hr).le)
    simp only [Finset.prod_singleton] at cmp
    exact (lo p hp).trans_le cmp
  have ab : B<A := by
    have : (B:ℚ)<A := by nlinarith [show (0:ℚ)<B by exact_mod_cast bpos]
    exact_mod_cast this
  have abQ : (B:ℚ)+1 ≤ A := by exact_mod_cast (show B+1≤A by omega)
  have bound : (∏ r∈P, weight u v r) ≤ (1+3*(1/(p:ℚ)))^P.card := by
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod
    · intro q hq; exact (by linarith [lo q hq])
    · intro q hq
      have le : (p:ℚ) ≤ q := by exact_mod_cast P.min'_le q hq
      have s := one_div_le_one_div_of_le ppos le
      have t := hi q hq
      rw [show (3:ℚ)/q = 3*(1/q) by ring] at t
      linarith
  have hp1 : 1/(p:ℚ)≤1 := (div_le_iff₀ ppos).mpr (by linarith)
  have bd := bound.trans (chord _ (by positivity) hp1 _)
  have pb := mul_le_mul_of_nonneg_left bd (show (0:ℚ)≤B by positivity)
  rw [eq] at pb
  have gap := abQ.trans pb
  field_simp at gap
  change p ≤ _
  exact_mod_cast (show (p:ℚ)≤B*(4:ℚ)^P.card by nlinarith)

def height (d : ℕ) := 2^d*(d+1)

def cap : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, D => let m := D*4^(k+1); max m (cap k (D*height m))

/-- Bound every block key in an exact rational product with key-dependent
numerator height and a reciprocal upper bound on the excess over one. -/
theorem bounded (k D : ℕ) {A B : ℕ} {P : Finset ℕ} {u v : ℕ → ℕ}
    (sz : P.card≤k) (pos : ∀ q∈P, 0<q) (hv : ∀ q∈P, 0<v q)
    (hu : ∀ q∈P, u q≤height q) (lo : ∀ q∈P, 1<weight u v q)
    (hi : ∀ q∈P, weight u v q≤1+3/(q:ℚ))
    (hb : 0<B) (hd : B≤D) (eq : (B:ℚ)*(∏ q∈P,weight u v q)=A) :
    ∀ q∈P, q≤cap k D := by
  induction k generalizing A B D P with
  | zero =>
    have h : P=∅ := Finset.card_eq_zero.mp (by omega)
    simp [h]
  | succ k ih =>
    intro q hq
    let non : P.Nonempty := ⟨q,hq⟩
    let p := P.min' non
    have hp : p∈P := P.min'_mem non
    let m := D*4^(k+1)
    have pm : p≤m := (smallest non pos lo hi hb eq).trans
      (Nat.mul_le_mul hd (Nat.pow_le_pow_right (by decide) sz))
    by_cases same : q=p
    · exact same ▸ (pm.trans (le_max_left ..))
    have erase : P=insert p (P.erase p) := (insert_erase hp).symm
    have eq' := eq
    conv at eq' => lhs; arg 2; rw [erase,prod_insert (notMem_erase _ _)]
    have vp : (v p:ℚ)≠0 := by exact_mod_cast (hv p hp).ne'
    have up : 0<u p := by
      by_contra! hz
      have z : u p=0 := by omega
      have impossible : (1:ℚ)<0 := by simpa [weight,z] using lo p hp
      exact (by decide : ¬(1:ℚ)<0) impossible
    have reduced : ((B*u p:ℕ):ℚ)*(∏ r∈P.erase p, weight u v r)=(A*v p:ℕ) := by
      push_cast
      change (B:ℚ)*(((u p:ℚ)/(v p:ℚ))*_) = _ at eq'
      field_simp [vp] at eq'
      linear_combination eq'
    have s' : (P.erase p).card≤k := by rw [card_erase_of_mem hp]; omega
    have hmono : height p ≤ height m := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) pm) (by omega)
    have below := ih (D*height m) s' (fun r hr => pos r (mem_erase.mp hr).2)
      (fun r hr => hv r (mem_erase.mp hr).2) (fun r hr => hu r (mem_erase.mp hr).2)
      (fun r hr => lo r (mem_erase.mp hr).2) (fun r hr => hi r (mem_erase.mp hr).2)
      (Nat.mul_pos hb up) (Nat.mul_le_mul hd ((hu p hp).trans hmono)) reduced
      q (mem_erase.mpr ⟨same,hq⟩)
    exact below.trans (le_max_right ..)

#print axioms bounded
/-- The term at index i in the unbroken chain with smallest prime b. -/
def term (b i : ℕ) := 2^i*(b-1)+1

private theorem term_step (b i : ℕ) : term b (i+1)+1=2*term b i := by
  simp only [term,pow_succ]
  ring

/-- Compress the Euler factors of one unbroken path into its endpoint fraction. -/
theorem run_product (b l : ℕ) (hb : 3≤b) :
    (∏ i ∈ range (l+1), ((term b i:ℚ)+1)/(term b i:ℚ)) =
      ((2:ℚ)^l*((b:ℚ)+1))/(term b l:ℚ) := by
  have h0 : term b 0=b := by simp [term,Nat.sub_add_cancel (by omega : 1≤b)]
  induction l with
  | zero => simp [h0]
  | succ l ih =>
    have step : (term b (l+1):ℚ)+1=2*(term b l:ℚ) := by exact_mod_cast term_step b l
    have p : (term b l:ℚ)≠0 := by exact_mod_cast (show term b l≠0 by simp [term])
    have t : (term b (l+1):ℚ)≠0 := by exact_mod_cast (show term b (l+1)≠0 by simp [term])
    rw [prod_range_succ,ih,step,pow_succ]
    field_simp
    <;> ring

/-- The compressed fraction meets the hypotheses of the height lemma. -/
theorem run_bounds (b l : ℕ) (hb : 3≤b) (hl : l<b-1) :
    2^l*(b+1)≤height b ∧
    1<((2:ℚ)^l*((b:ℚ)+1))/(term b l:ℚ) ∧
    ((2:ℚ)^l*((b:ℚ)+1))/(term b l:ℚ)≤1+3/(b:ℚ) := by
  refine ⟨Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  have pos : (0:ℚ)<term b l := by exact_mod_cast (show 0<term b l by simp [term])
  have lo : (1:ℚ)≤2^l := one_le_pow₀ (by norm_num)
  have bz : 0<(b:ℚ) := by exact_mod_cast (show 0<b by omega)
  have bthree : (3:ℚ)≤b := by exact_mod_cast hb
  have val : (term b l:ℚ)=(2:ℚ)^l*((b:ℚ)-1)+1 := by
    simp [term,Nat.cast_sub (by omega : 1≤b)]
  constructor
  · apply (lt_div_iff₀ pos).mpr
    rw [val]
    nlinarith
  · apply (div_le_iff₀ pos).mpr
    rw [val]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr bthree) (show (0:ℚ)≤2^l by positivity)]

#print axioms run_product
#print axioms run_bounds

/-- If the ordinary-prime product is presented as k unbroken paths,
the binary exponent has an effective cutoff, regardless of individual
dyadic valuations. The additional block is the binary prime-power seed. -/
theorem seed_bound {a A B k D : ℕ} {S : Finset ℕ} {len : ℕ → ℕ}
    (cnt : S.card≤k) (base : ∀ b∈S, 3≤b)
    (short : ∀ b∈S, len b<b-1) (sep : 2^a∉S) (hb : 0<B) (hd : B≤D)
    (eq : (B:ℚ)*((((2^a:ℕ):ℚ)+1)/((2^a:ℕ):ℚ)*
        (∏ b∈S, ∏ i∈range (len b+1), ((term b i:ℚ)+1)/(term b i:ℚ)))=A) :
    2^a≤cap (k+1) D := by
  let y := 2^a
  let u := fun b : ℕ => if b=y then b+1 else 2^(len b)*(b+1)
  let v := fun b : ℕ => if b=y then b else term b (len b)
  have sy : y∉S := sep
  have yp : 0<y := by dsimp [y]; positivity
  have ypQ : 0<(y:ℚ) := by exact_mod_cast yp
  have seed : weight u v y = ((y:ℚ)+1)/y := by simp [weight,u,v]
  have run {b : ℕ} (mb : b∈S) : weight u v b =
      ((2:ℚ)^(len b)*((b:ℚ)+1))/(term b (len b):ℚ) := by
    have ne : b≠y := fun z => sy (z ▸ mb)
    simp [weight,u,v,ne]
  have prod : (∏ b∈S,weight u v b) =
      ∏ b∈S,∏ i∈range (len b+1), ((term b i:ℚ)+1)/(term b i:ℚ) := by
    apply prod_congr rfl
    intro b mb
    rw [run mb,run_product _ _ (base b mb)]
  apply bounded (k+1) D (P:=insert y S) (u:=u) (v:=v) (A:=A) (B:=B)
  · rw [card_insert_of_notMem sep]; omega
  · intro b h
    rcases mem_insert.mp h with rfl|mb
    · exact yp
    · have := base b mb; omega
  · intro b h
    rcases mem_insert.mp h with rfl|mb
    · simpa [v] using yp
    · have ne : b≠y := fun z => sy (z ▸ mb)
      simp [v,ne,term]
  · intro b h
    rcases mem_insert.mp h with rfl|mb
    · simpa [u,height] using Nat.le_mul_of_pos_left (y+1) (show 0<2^y by positivity)
    · have ne : b≠y := fun z => sy (z ▸ mb)
      simpa [u,ne] using (run_bounds b _ (base b mb) (short b mb)).1
  · intro b h
    rcases mem_insert.mp h with rfl|mb
    · rw [seed,lt_div_iff₀ ypQ]; linarith
    · rw [run mb]; exact (run_bounds b _ (base b mb) (short b mb)).2.1
  · intro b h
    rcases mem_insert.mp h with rfl|mb
    · rw [seed]; field_simp; linarith
    · rw [run mb]; exact (run_bounds b _ (base b mb) (short b mb)).2.2
  · exact hb
  · exact hd
  · rw [prod_insert sep,seed,prod]
    exact eq
  · exact mem_insert_self _ _

#print axioms seed_bound

/- Generalization in the distinguished prime of the public Erdos1052 R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3 graph count. -/
lemma short_chain {r j : ℕ} (hp : r.Prime) (h2 : r ≠ 2)
    (h : ∀ i ≤ j, (term r i).Prime) : j < r-1 := by
  have hr:=hp.two_le
  have co : r.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun dv => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dv))
  have fermat : 2^(r-1) ≡ 1 [MOD r] := Nat.ModEq.pow_card_sub_one_eq_one hp co.symm
  have dx : r ∣ term r (r-1) := by
    have e:=(fermat.mul_right (r-1)).add_right 1
    apply Nat.dvd_of_mod_eq_zero
    change (2^(r-1)*(r-1)+1)%r=(1*(r-1)+1)%r at e
    simpa [term,Nat.sub_add_cancel (by omega : 1 ≤ r)] using e
  by_contra! nj
  have big : 1 < 2^(r-1) := Nat.one_lt_pow (by omega) (by decide)
  have product := Nat.mul_lt_mul_of_pos_right big (show 0 < r-1 by omega)
  have ne : r < term r (r-1) := by dsimp only [term];omega
  exact ne.ne ((Nat.prime_dvd_prime_iff_eq hp (h _ nj)).mp dx)


def minima (P : Finset ℕ) := P.filter (fun p => ¬∃ q∈P,p+1=2*q)

def path (P : Finset ℕ) (b i : ℕ) : Prop := ∀ t ≤ i, term b t∈P

private theorem path_cover {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (p : ℕ) (hp : p∈P) :
    ∃ b∈minima P, ∃ i, term b i=p ∧ path P b i := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have pp := (pr p hp).1.two_le
    by_cases plain : ∃ q∈P, p+1=2*q
    · obtain ⟨q,hq,hpq⟩ := plain
      obtain ⟨b,hb,i,hi,run⟩ := ih q (by omega) hq
      have step := term_step b i
      have top : term b (i+1)=p := by omega
      refine ⟨b,hb,i+1,top,?_⟩
      intro t ht
      by_cases eq : t=i+1
      · simpa [eq,top] using hp
      · exact run t (by omega)
    · have z : term p 0=p := by simp [term,Nat.sub_add_cancel (by omega : 1≤p)]
      exact ⟨p,mem_filter.mpr ⟨hp,plain⟩,0,z,fun t ht => by
        have eq : t=0 := by omega
        simpa [eq,z] using hp⟩

private theorem path_coordinates {P : Finset ℕ} {b c i j : ℕ}
    (hb : b∈minima P) (hc : c∈minima P)
    (bp : 1≤b) (cp : 1≤c)
    (rb : path P b i) (rc : path P c j)
    (eq : term b i=term c j) : b=c ∧ i=j := by
  have bz : term b 0=b := by simp [term,Nat.sub_add_cancel bp]
  have cz : term c 0=c := by simp [term,Nat.sub_add_cancel cp]
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨by simpa [bz,cz] using eq,rfl⟩
    | succ j =>
      exfalso
      apply (mem_filter.mp hb).2
      exact ⟨term c j,rc j (by omega),by rw [←bz,eq,term_step]⟩
  | succ i ih =>
    cases j with
    | zero =>
      exfalso
      apply (mem_filter.mp hc).2
      exact ⟨term b i,rb i (by omega),by rw [←cz,←eq,term_step]⟩
    | succ j =>
      have same : term b i=term c j := by
        have le := term_step b i
        have ri := term_step c j
        omega
      obtain ⟨bc,ij⟩ := ih (fun t ht => rb t (by omega)) (fun t ht => rc t (by omega)) same
      exact ⟨bc,by omega⟩

/-- Canonical decomposition of a finite set of odd primes into maximal
paths p+1=2q. The resulting product identity holds for every weight. -/
theorem path_partition {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) :
    ∃ len : ℕ→ℕ, (∀ b∈minima P, len b<b-1) ∧
    ∀ f : ℕ→ℚ, (∏p∈P,f p) = ∏b∈minima P,∏i∈range (len b+1),f (term b i) := by
  classical
  let I := fun b => (range b).filter (path P b)
  let len := fun b => (I b).sup id
  have base {b : ℕ} (hb : b∈minima P) : b∈P := (mem_filter.mp hb).1
  have bz {b : ℕ} (hb : b∈minima P) : term b 0=b :=
    by simp [term,Nat.sub_add_cancel (show 1≤b by have := (pr b (base hb)).1.two_le;omega)]
  have zmem {b : ℕ} (hb : b∈minima P) : 0∈I b := by
    refine mem_filter.mpr ⟨mem_range.mpr (pr b (base hb)).1.pos,?_⟩
    intro t ht
    have eq : t=0 := by omega
    simpa [eq,bz hb] using base hb
  have reached {b : ℕ} (hb : b∈minima P) : len b∈I b := by
    let hn : (I b).Nonempty := ⟨0,zmem hb⟩
    have e : len b=(I b).max' hn := by
      apply le_antisymm
      · exact Finset.sup_le (fun i hi => (I b).le_max' i hi)
      · exact Finset.le_sup (f:=id) ((I b).max'_mem hn)
    rw [e]
    exact (I b).max'_mem hn
  have run {b : ℕ} (hb : b∈minima P) : path P b (len b) := (mem_filter.mp (reached hb)).2
  have short {b i : ℕ} (hb : b∈minima P) (hi : path P b i) : i<b-1 :=
    short_chain (pr b (base hb)).1 (pr b (base hb)).2 (fun t ht => (pr _ (hi t ht)).1)
  refine ⟨len,fun b hb => short hb (run hb),?_⟩
  intro f
  let L := fun b => (range (len b+1)).image (term b)
  have union : (minima P).biUnion L=P := by
    ext p
    constructor
    · intro hp
      obtain ⟨b,hb,hm⟩ := mem_biUnion.mp hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      exact run hb i (by have := mem_range.mp hi;omega)
    · intro hp
      obtain ⟨b,hb,i,eq,ri⟩ := path_cover pr p hp
      have im : i∈I b := mem_filter.mpr ⟨mem_range.mpr (by have := short hb ri;omega),ri⟩
      have il : i≤len b := Finset.le_sup (f:=id) im
      exact mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨i,mem_range.mpr (by omega),eq⟩⟩
  have coords {b c i j : ℕ} (hb : b∈minima P) (hc : c∈minima P)
      (hi : i∈range (len b+1)) (hj : j∈range (len c+1))
      (eq : term b i=term c j) : b=c ∧ i=j := by
    apply path_coordinates hb hc (by have := (pr b (base hb)).1.two_le;omega)
      (by have := (pr c (base hc)).1.two_le;omega) _ _ eq
    · intro t ht; exact run hb t (by have := mem_range.mp hi;omega)
    · intro t ht; exact run hc t (by have := mem_range.mp hj;omega)
  have dis : ((minima P):Set ℕ).PairwiseDisjoint L := by
    intro b hb c hc ne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,hi,ei⟩ := mem_image.mp hp
    obtain ⟨j,hj,ej⟩ := mem_image.mp hq
    exact ne (coords hb hc hi hj (ei.trans ej.symm)).1
  calc
    (∏ p∈P,f p) = ∏ p∈(minima P).biUnion L,f p := by rw [union]
    _ = ∏ b∈minima P,∏ p∈L b,f p := prod_biUnion dis
    _ = _ := by
      apply prod_congr rfl
      intro b hb
      exact prod_image (fun i hi j hj eq => (coords hb hb hi hj eq).2)

/-- An exact Euler product with distinct ordinary supply, at most W wide
primes and at most J shifts divisible by the distinguished prime z has
an explicit bound for its binary seed. No pointwise bound on v₂ is needed. -/
lemma branch_childrenCore {K : ℕ} {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (closed : ∀ r, r.Prime → r ≠ 2 → ¬r ∣ K → ∀ p ∈ P, r ∣ p+1 → r ∈ P)
    (square : ∀ r, r.Prime → r ≠ 2 → ¬r ∣ K → ∀ p ∈ P, ¬r*r ∣ p+1)
    {p : ℕ} (hp : p ∈ P) (low : ¬4 ∣ p+1) (clean : K.Coprime (p+1)) :
    1+(if p ∈ (P.filter (fun x => ¬∃ r ∈ P, x+1=2*r)) then 1 else 0) ≤ (P.filter (fun r => r ∣ p+1)).card := by
  have pp:=pr p hp
  have po:=pp.1.odd_of_ne_two pp.2
  obtain ⟨m,hm⟩:=po
  let x:=m+1
  have eq : p+1=2*x := by dsimp [x];omega
  have px:=pp.1.two_le
  have large : 1 < x := by omega
  have odd : ¬2 ∣ x := fun e => low (by rw [eq];exact Nat.mul_dvd_mul_left 2 e)
  let r:=x.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rd : r ∣ x := Nat.minFac_dvd _
  have all {t : ℕ} (pt : t.Prime) (ht : t ∣ x) :
      t ∈ P.filter (fun child => child ∣ p+1) ∧ t ≠ 2 ∧ ¬t ∣ K := by
    have d : t ∣ p+1 := eq ▸ dvd_mul_of_dvd_right ht _
    have nt : t ≠ 2 := by rintro rfl;exact odd ht
    have th : ¬t ∣ K := fun h => pt.not_dvd_one (by
      have dd := Nat.dvd_gcd h d
      simpa only [clean.gcd_eq_one] using dd)
    exact ⟨mem_filter.mpr ⟨closed _ pt nt th _ hp d,d⟩,nt,th⟩
  obtain ⟨rm,r2,r3⟩:=all rp rd
  by_cases ex : p ∈ (P.filter (fun x => ¬∃ r ∈ P, x+1=2*r))
  · rw [if_pos ex]
    obtain ⟨f,hz⟩:=rd
    have nz : f ≠ 1 := by
      intro h;rw [h,mul_one] at hz
      exact (mem_filter.mp ex).2 ⟨r,(mem_filter.mp rm).1,by omega⟩
    let t:=f.minFac
    have tp : t.Prime := Nat.minFac_prime nz
    have tz : t ∣ f := Nat.minFac_dvd _
    have tx : t ∣ x := hz ▸ dvd_mul_of_dvd_right tz _
    have neq : r ≠ t := by
      intro h
      have sq : r*r ∣ x := by rw [hz];exact Nat.mul_dvd_mul_left _ (h ▸ tz)
      exact square r rp r2 r3 p hp (eq ▸ dvd_mul_of_dvd_right sq _)
    exact one_lt_card.mpr ⟨r,rm,t,(all tp tx).1,neq⟩
  · rw [if_neg ex]
    exact card_pos.mpr ⟨r,rm⟩

theorem exceptional_countCore {K : ℕ} {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (closed : ∀ r, r.Prime → r ≠ 2 → ¬r ∣ K → ∀ p ∈ P, r ∣ p+1 → r ∈ P)
    (owned : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (square : ∀ r, r.Prime → r ≠ 2 → ¬r ∣ K → ∀ p ∈ P, ¬r*r ∣ p+1) :
    ((P.filter (fun x => ¬∃ r ∈ P, x+1=2*r))).card ≤ 2*((P.filter (fun p => 4 ∣ p+1)).card+
      (P.filter (fun p => ¬K.Coprime (p+1))).card) := by
  let children:=fun p => P.filter (fun r => r ∣ p+1)
  have dis : (P : Set ℕ).PairwiseDisjoint children := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r hr hr'
    exact ne (owned r (mem_filter.mp hr).1 p hp q hq (mem_filter.mp hr).2 (mem_filter.mp hr').2)
  have small : P.biUnion children ⊆ P := by
    intro r hr;obtain ⟨q,_,hq⟩:=mem_biUnion.mp hr;exact (mem_filter.mp hq).1
  have edges:=card_le_card small
  rw [card_biUnion dis] at edges
  have sumB:=sum_le_sum (s:=P) (f:=fun p => 1+(if p ∈ (P.filter (fun x => ¬∃ r ∈ P, x+1=2*r)) then 1 else 0 : ℕ))
    (g:=fun p => (children p).card+((if 4 ∣ p+1 then 1 else 0)+(if ¬K.Coprime (p+1) then 1 else 0))*2)
    (fun p hp => by
      by_cases hi : 4 ∣ p+1
      · simp only [if_pos hi];split_ifs <;> omega
      by_cases cl : ¬K.Coprime (p+1)
      · simp only [if_neg hi,if_pos cl];split_ifs <;> omega
      simpa [hi,cl,children] using branch_childrenCore pr closed square hp hi (not_not.mp cl))
  simp only [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,mul_one,sum_boole] at sumB
  have ex : P.filter (fun p => p ∈ (P.filter (fun x => ¬∃ r ∈ P, x+1=2*r)))=(P.filter (fun x => ¬∃ r ∈ P, x+1=2*r)) := by
    ext x;simp only [mem_filter];tauto
  rw [ex] at sumB
  simp only [Nat.cast_id] at sumB
  omega


#print axioms exceptional_countCore

theorem wide_prime_cutoffCore {P : Finset ℕ} {a K W J A B D : ℕ}
    (ha : 0<a) (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (closed : ∀ r, r.Prime → r ≠ 2 → ¬r ∣ K → ∀ p ∈ P, r ∣ p+1 → r ∈ P)
    (owned : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (square : ∀ r, r.Prime → r ≠ 2 → ¬r ∣ K → ∀ p ∈ P, ¬r*r ∣ p+1)
    (wide : (P.filter (fun p => 4∣p+1)).card ≤ W)
    (marked : (P.filter (fun p => ¬K.Coprime (p+1))).card ≤ J)
    (hb : 0<B) (hd : B≤D)
    (eq : (B:ℚ)*((((2^a:ℕ):ℚ)+1)/((2^a:ℕ):ℚ)*
       (∏ p∈P,((p:ℚ)+1)/(p:ℚ)))=A) :
    2^a≤cap (2*(W+J)+1) D := by
  obtain ⟨len,short,decomp⟩ := path_partition pr
  have count := exceptional_countCore pr closed owned square
  apply seed_bound (S:=minima P) (len:=len) (A:=A) (B:=B)
  · change (P.filter _).card≤_
    omega
  · intro b hb
    have h := pr b (mem_filter.mp hb).1
    have := h.1.two_le
    omega
  · exact short
  · intro h
    have p := pr (2^a) (mem_filter.mp h).1
    exact p.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two p.1).mp
      (dvd_pow_self 2 ha.ne')).symm
  · exact hb
  · exact hd
  · rw [←decomp (fun p => ((p:ℚ)+1)/(p:ℚ))]
    exact eq

#print axioms wide_prime_cutoffCore


end FixedWideBinarySlice
namespace FixedWideBinarySlice
open Finset
/-- The prime-index fibre alone bounds the moving index if its own wide
vertices and 257 charge are bounded. All other fibres can have arbitrary width. -/
theorem prime_fibre_width {P : Finset ℕ} {l S C W E : ℕ} (hl : 0 < l)
    (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (closed : ∀ r, r.Prime → r≠2 → ¬r∣257 → ∀ p∈P,r∣p+1 → r∈P)
    (owned : ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q)
    (square : ∀ r,r.Prime → r≠2 → ¬r∣257 → ∀ p∈P, ¬r*r∣p+1)
    (wide : (P.filter (fun p => 4∣p+1)).card ≤ W)
    (marked : (P.filter (fun p => ¬Nat.Coprime 257 (p+1))).card ≤ E)
    (charge : C ≤ E)
    (upper : (∏ p∈P,((p:ℚ)+1)/p)<2)
    (mass : ((2:ℚ)^(8*l)+1)*(∏ p∈P,((p:ℚ)+1)/p)=2^S*257^(C+1)) :
    2^(8*l) ≤ cap (2*(W+E)+1) (257^(E+1)) := by
  let X : ℚ := 2^(8*l)
  let U : ℚ := 2^S
  let A : ℕ := 257^(C+1)
  let M : ℚ := ∏ p∈P,((p:ℚ)+1)/p
  have lower : 1 ≤ M := by
    apply Finset.one_le_prod
    intro p hp
    have pos : 0 < (p:ℚ) := by exact_mod_cast (pr p hp).1.pos
    apply (le_div_iff₀ pos).mpr
    linarith
  have eq : (X+1)*M = U*(A:ℚ) := by simpa [X,U,M,A] using mass
  have x1 : 1 ≤ X := one_le_pow₀ (by norm_num : (1:ℚ)≤2)
  have up : M < 2 := upper
  have al : 257 ≤ (A:ℚ) := by
    dsimp [A]
    push_cast
    rw [pow_succ]
    linarith [(show (1:ℚ)≤257^C from one_le_pow₀ (by norm_num))]
  have le : S ≤ 8*l := by
    by_contra! h
    have xu : X ≤ U := pow_le_pow_right₀ (by norm_num) h.le
    nlinarith [mul_nonneg (sub_nonneg.mpr xu) (show (0:ℚ) ≤ 257 by norm_num),
      mul_nonneg (show 0 ≤ U by linarith) (sub_nonneg.mpr al),
      mul_pos (show 0 < X+1 by linarith) (sub_pos.mpr up)]
  let B : ℕ := 2^(8*l-S)
  have bpos : 0 < B := by dsimp [B]; positivity
  have bpow : (B:ℚ)*U=X := by
    dsimp [B,U,X]
    push_cast
    rw [← pow_add,Nat.sub_add_cancel le]
  have main : (B:ℚ)*((X+1)/X*M)=A := by
    have xp : X≠0 := by linarith
    field_simp [xp]
    linear_combination (B:ℚ)*eq + (A:ℚ)*bpow
  have bm : (B:ℚ) ≤ A := by
    have ge : 1 ≤ (X+1)/X := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have both := one_le_mul_of_one_le_of_one_le ge lower
    rw [← main]
    simpa using mul_le_mul_of_nonneg_left both (Nat.cast_nonneg B : (0:ℚ) ≤ B)
  apply wide_prime_cutoffCore (K:=257) (a:=8*l) (A:=A) (B:=B) (by omega) pr closed owned square wide marked bpos
  · exact (show B≤A by exact_mod_cast bm).trans (Nat.pow_le_pow_right (by decide) (by omega : C+1≤E+1))
  · simpa [X,M] using main
#print axioms prime_fibre_width
end FixedWideBinarySlice

/- Supply facts from the published original-balance reduction. -/
namespace OriginalSupply
open Finset
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


end OriginalSupply
open Finset
open OriginalSupply (facts S_sq)

namespace Fixed257CanonicalFibre

/-- Root a fibre at the ordinary primes dividing F and close downwards along
all ordinary prime divisors of each shift. -/
noncomputable def descendants (P : Finset ℕ) (F : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ r∈P, r∣F ∧
    Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) r p)

/- The grouping calculation is adapted from Erdos1052MiddleAllocation.grouped
in checker-991.lean; the root set here is the chosen binary subfactor. -/
private theorem fact_pow_apply {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e).factorization q = if p=q then e else 0 := by
  rw [hp.factorization_pow, Finsupp.single_apply]

private theorem fact_prod_primes {T : Finset ℕ} (hT : ∀ p∈T,p.Prime) (q : ℕ) :
    (∏ p∈T,p).factorization q = if q∈T then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hT p hp).ne_zero)]
  calc
    ∑ p∈T,p.factorization q = ∑ p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      simpa only [pow_one] using fact_pow_apply (hT p hp) 1 q
    _ = _ := Finset.sum_ite_eq' T q (fun _ => 1)

private theorem grouped {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (hT : ∀ p∈T,p.Prime ∧ p≠2 ∧ p≠257)
    (hsupp : ∀ p, p.Prime → p≠2 → p≠257 → (p∣X ↔ p∈T))
    (hsimple : ∀ p∈T, ¬p^2∣X) :
    X = 2^X.factorization 2 * 257^X.factorization 257 * ∏ p∈T,p := by
  have prod_ne : ∏ p∈T,p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  apply Nat.eq_of_factorization_eq hX (mul_ne_zero (by positivity) prod_ne)
  intro q
  rw [Nat.factorization_mul (by positivity) prod_ne, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    fact_pow_apply Nat.prime_two, fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hT p hp).1)]
  by_cases q2 : q=2
  · subst q
    simp [show 2∉T from fun h => (hT 2 h).2.1 rfl]
  by_cases q257 : q=257
  · subst q
    simp [show 257∉T from fun h => (hT 257 h).2.2 rfl]
  simp only [Ne.symm q2,Ne.symm q257,if_false,add_zero,zero_add]
  by_cases hq : q∈T
  · rw [if_pos hq]
    have pr := (hT q hq).1
    have h1 := (pr.dvd_iff_one_le_factorization hX).mp ((hsupp q pr q2 q257).mpr hq)
    have h2 : ¬2 ≤ X.factorization q :=
      fun he => hsimple q hq ((pr.pow_dvd_iff_le_factorization hX).mpr he)
    omega
  · rw [if_neg hq]
    by_cases pr : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ((hsupp q pr q2 q257).mp h))
    · exact Nat.factorization_eq_zero_of_not_prime X pr

/-- Exact forest cancellation from the original unitary balance. Both charges
are the actual sums of valuations on the canonical descendant set. -/
theorem fibre_product {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    F*(∏p∈T,(p+1)) =
      2^(∑p∈T,(p+1).factorization 2) * 257^(∑p∈T,(p+1).factorization 257) * ∏p∈T,p := by
  classical
  let T := descendants P F
  have sub : T⊆P := Finset.filter_subset _ _
  have posF : F≠0 := fun h => f2 (h ▸ dvd_zero 2)
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {p : ℕ} (hne : p≠257) : p∉({257}:Finset ℕ) := by simpa using hne
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift,root,_,_,_,_,_,_⟩ := facts primeP core bal
  have hRoot {p : ℕ} (hp : p∈P) (hd : p∣F) : p∈T :=
    mem_filter.mpr ⟨hp,p,hp,hd,Relation.ReflTransGen.refl⟩
  have hShift {p q : ℕ} (hp : p∈T) (hq : q∈P) (hd : q∣p+1) : q∈T := by
    obtain ⟨hpP,r,hr,hrF,path⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,r,hr,hrF,path.tail ⟨hpP,hq,hd⟩⟩
  have hin {q : ℕ} (hq : q∈T) : q∣F ∨ ∃ p∈T,q∣p+1 := by
    obtain ⟨_,r,hr,hrF,path⟩ := mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hrF
    | tail prev step => exact Or.inr ⟨_,mem_filter.mpr ⟨step.1,r,hr,hrF,prev⟩,step.2.2⟩
  let X := F * ∏p∈T,(p+1)
  have hprod : ∏p∈T,(p+1) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hX : X≠0 := mul_ne_zero posF hprod
  have supp (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp257 : p≠257) : p∣X ↔ p∈T := by
    constructor
    · intro hd
      rcases hp.dvd_mul.mp hd with d | d
      · exact hRoot (root p hp hp2 (excl hp257) (d.trans divF)) d
      · obtain ⟨r,hr,hrd⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
        exact hShift hr (shift p hp hp2 (excl hp257) r (sub hr) hrd) hrd
    · intro h
      rcases hin h with d | ⟨r,hr,rd⟩
      · exact d.mul_right _
      · exact (rd.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hr)).mul_left F
  have hXdiv : X ∣ (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) :=
    mul_dvd_mul (dvd_mul_of_dvd_left divF _) (prod_dvd_prod_of_subset T P _ sub)
  have hSimple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro hd
    obtain ⟨pr,ne2,nez⟩ := hP p (sub hp)
    exact S_sq primeP core bal pr ne2 (excl nez) ((by simpa only [pow_two] using hd : p*p∣X).trans hXdiv)
  have hgroup := grouped hX (fun p hp => hP p (sub hp)) supp hSimple
  have valuation (q : ℕ) (nq : ¬q∣F) : X.factorization q=∑p∈T,(p+1).factorization q := by
    dsimp only [X]
    rw [Nat.factorization_mul posF hprod,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nq,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),zero_add]
  rw [valuation 2 f2,valuation 257 f257] at hgroup
  exact hgroup

theorem euler_mass {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    (∏p∈T,((p:ℚ)+1)/(p:ℚ)) =
      (2:ℚ)^(∑p∈T,(p+1).factorization 2) * (257:ℚ)^(∑p∈T,(p+1).factorization 257) / F := by
  classical
  let T := descendants P F
  have hn := fibre_product hP bal divF f2 f257
  have eq := congrArg (fun n : ℕ => (n:ℚ)) hn
  have fp : (F:ℚ)≠0 := by exact_mod_cast (show F≠0 from fun h => f2 (h ▸ dvd_zero 2))
  have sub : T⊆P := Finset.filter_subset _ _
  have den : (∏p∈T,(p:ℚ))≠0 :=
    prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (hP p (sub hp)).1.ne_zero)
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = _
  rw [Finset.prod_div_distrib]
  apply (div_eq_div_iff den fp).mpr
  push_cast at eq
  simpa only [mul_comm (F:ℚ)] using eq

#print axioms fibre_product
#print axioms euler_mass
private theorem unique_root {α : Type*} {R : α → α → Prop}
    (one : ∀ {x y z}, R x z → R y z → x=y)
    {r s : α} (rseed : ∀ x, ¬ R x r) (sseed : ∀ x, ¬ R x s)
    {p : α} (A : Relation.ReflTransGen R r p) (B : Relation.ReflTransGen R s p) : r=s := by
  induction A with
  | refl =>
    cases B with
    | refl => rfl
    | tail _ edge => exact (rseed _ edge).elim
  | tail _ edge ih =>
    cases B with
    | refl => exact (sseed _ edge).elim
    | tail prev edge' =>
      obtain rfl := one edge edge'
      exact ih prev

/-- Coprime factors of the binary seed give genuinely disjoint canonical
fibres: an ordinary vertex has a unique parent, and a binary root has none. -/
theorem disjoint {a e F G : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (dF : F∣2^a+1) (dG : G∣2^a+1) (cop : Nat.Coprime F G) :
    Disjoint (descendants P F) (descendants P G) := by
  classical
  let R := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have excl {p : ℕ} (hp : p∈P) : p∉({257}:Finset ℕ) := by simpa using (hP p hp).2.2
  obtain ⟨_,_,owned,noParent,_,_,_,_⟩ := facts primeP core bal
  have one {x y z : ℕ} (X : R x z) (Y : R y z) : x=y :=
    owned z (hP z X.2.1).1 (hP z X.2.1).2.1 (excl X.2.1) x X.1 y Y.1 X.2.2 Y.2.2
  have noroot {r : ℕ} (inP : r∈P) (root : r∣2^a+1) (x : ℕ) (edge : R x r) : False :=
    noParent r (hP r inP).1 (hP r inP).2.1 (excl inP) root x edge.1 edge.2.2
  apply Finset.disjoint_left.mpr
  intro p hF hG
  obtain ⟨_,r,hr,rf,pathF⟩ := Finset.mem_filter.mp hF
  obtain ⟨_,s,hs,sg,pathG⟩ := Finset.mem_filter.mp hG
  have same : r=s := unique_root (R:=R) one (noroot hr (rf.trans dF))
    (noroot hs (sg.trans dG)) pathF pathG
  subst s
  have common := Nat.dvd_gcd rf sg
  rw [cop.gcd_eq_one] at common
  exact (hP r hr).1.not_dvd_one common

#print axioms disjoint

/-- Normalize a binary root factor by the chosen dyadic degree D. -/
theorem normalized_mass {a e F : ℕ} {P : Finset ℕ} (D : ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) :
    let T := descendants P F
    let C := ∑p∈T,(p+1).factorization 257
    ∃ b : ℤ, (∏p∈T,((p:ℚ)+1)/(p:ℚ)) =
      (2:ℚ)^b*(257/256:ℚ)^C/((F:ℚ)/2^D) := by
  let T := descendants P F
  let S := ∑p∈T,(p+1).factorization 2
  let C := ∑p∈T,(p+1).factorization 257
  refine ⟨((S+8*C:ℕ):ℤ)-(D:ℤ), ?_⟩
  have mass := euler_mass hP bal divF f2 f257
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = (2:ℚ)^(((S+8*C:ℕ):ℤ)-(D:ℤ))*(257/256:ℚ)^C/((F:ℚ)/2^D)
  change (∏p∈T,((p:ℚ)+1)/(p:ℚ)) = (2:ℚ)^S*257^C/F at mass
  rw [mass,zpow_natCast_sub_natCast₀ (by norm_num : (2:ℚ)≠0),pow_add,pow_mul,
    show (2:ℚ)^8=256 by norm_num,div_pow]
  field_simp

#print axioms normalized_mass

private def factor (p : ℕ) : ℚ := ((p:ℚ)+1)/p

private theorem factor_gt {p : ℕ} (hp : p.Prime) : 1 < factor p := by
  have pos : (0:ℚ) < p := by exact_mod_cast hp.pos
  change 1 < ((p:ℚ)+1)/p
  rw [lt_div_iff₀ pos]
  linarith

theorem mass_gt_one {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (divF : F∣2^a+1) (f2 : ¬2∣F) (f257 : ¬257∣F) (nontrivial : 1<F) :
    1 < ∏p∈descendants P F, ((p:ℚ)+1)/(p:ℚ) := by
  classical
  let T := descendants P F
  have sub : T⊆P := Finset.filter_subset _ _
  have nonempty : T.Nonempty := by
    by_contra! h
    have eq := fibre_product hP bal divF f2 f257
    change T=∅ at h
    change F*(∏p∈T,(p+1)) =
      2^(∑p∈T,(p+1).factorization 2) * 257^(∑p∈T,(p+1).factorization 257) * ∏p∈T,p at eq
    simp [h] at eq
    omega
  obtain ⟨q,hq⟩ := nonempty
  have unit : ∀p∈T, 1<factor p := fun p hp => factor_gt (hP p (sub hp)).1
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=factor) (singleton_subset_iff.mpr hq)
    (fun p _ => by unfold factor; positivity) (fun p hp _ => (unit p hp).le)
  rw [Finset.prod_singleton] at cmp
  exact (unit q hq).trans_le cmp

private theorem full_mass {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ∏p∈P,factor p < 2 := by
  let A : ℚ := (2:ℚ)^a
  let C : ℚ := (257:ℚ)^e
  have Ecast : (A+1)*(1+C)*(∏p∈P,((p:ℚ)+1)) = 2*A*C*(∏p∈P,(p:ℚ)) := by
    simpa only [A,C,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_prod,pow_succ',mul_assoc] using congrArg (fun z : ℕ => (z:ℚ)) E
  have hPnz : ∏p∈P,(p:ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hP p hp).ne_zero
  have hA : 0<A := by dsimp [A]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hc : 0 < (A+1)*(1+C) := by positivity
  have weighted : (A+1)*(1+C)*(∏p∈P,factor p) = 2*A*C := by
    simp only [factor,Finset.prod_div_distrib]
    rw [← mul_div_assoc, div_eq_iff hPnz]
    exact Ecast
  apply (mul_lt_mul_iff_left₀ hc).mp
  rw [mul_comm (∏ p∈P, factor p), weighted]
  nlinarith

theorem pair_mass_lt_two {a e F G : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (dF : F∣2^a+1) (dG : G∣2^a+1) (cop : Nat.Coprime F G) :
    (∏p∈descendants P F,((p:ℚ)+1)/(p:ℚ)) * (∏p∈descendants P G,((p:ℚ)+1)/(p:ℚ)) < 2 := by
  classical
  change (∏p∈descendants P F,factor p) * (∏p∈descendants P G,factor p) < 2
  rw [← Finset.prod_union (disjoint hP bal dF dG cop)]
  have sub : descendants P F ∪ descendants P G ⊆ P :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=factor) sub
    (fun p _ => by unfold factor; positivity)
    (fun p hp _ => (factor_gt (hP p hp).1).le)
  exact cmp.trans_lt (full_mass (fun p hp => (hP p hp).1) bal)

#print axioms mass_gt_one
#print axioms pair_mass_lt_two

/-- All ordinary shifts together spend exactly the repeat exponent less the seed charge. -/
theorem all_charge {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^a+1).factorization 257=1) :
    1+∑p∈P,(p+1).factorization 257=e := by
  have nz : ¬257∣1+257^e := by
    rw [add_comm,Nat.dvd_add_right (dvd_pow_self 257 he.ne')]
    decide
  have hprod : ∏p∈P,(p+1) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hplain : ∏p∈P,p ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have no : 257∉P := fun hp => (hP 257 hp).2.2 rfl
  have eq := congrArg (fun z : ℕ => z.factorization 257) bal
  change ((2^a+1)*(1+257^e)*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*(1+257^e)≠0) hprod,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^a+1≠0) (by positivity : 1+257^e≠0),Finsupp.add_apply,
    seed,Nat.factorization_eq_zero_of_not_dvd nz,Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity : 2^(a+1)*257^e≠0) hplain,Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2^(a+1)≠0) (by positivity : 257^e≠0),Finsupp.add_apply,
    fact_pow_apply Nat.prime_two,fact_pow_apply (by norm_num : Nat.Prime 257),
    fact_prod_primes (fun p hp => (hP p hp).1) 257,if_neg no] at eq
  simpa using eq

/-- Any finite family of pairwise coprime divisorial subfactors spends no
more than the ordinary shifts in total, even when some factors equal one. -/
theorem family_charge {a e : ℕ} {P I : Finset ℕ} (F : ℕ → ℕ)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (he : 0<e) (seed : (2^a+1).factorization 257=1)
    (dF : ∀ i∈I,F i∣2^a+1) (cp : ∀ i∈I, ∀ j∈I,i≠j → Nat.Coprime (F i) (F j)) :
    1+(∑i∈I, ∑p∈descendants P (F i),(p+1).factorization 257) ≤ e := by
  classical
  have dj : (I : Set ℕ).PairwiseDisjoint (fun i => descendants P (F i)) :=
    fun i hi j hj ne => disjoint hP bal (dF i hi) (dF j hj) (cp i hi j hj ne)
  have sub : (I.biUnion (fun i => descendants P (F i))) ⊆ P := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.filter_subset _ _) hi
  rw [← Finset.sum_biUnion dj]
  have cmp := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 257)
    sub (fun _ _ _ => Nat.zero_le _)
  have total := all_charge hP bal he seed
  omega

#print axioms family_charge

end Fixed257CanonicalFibre
namespace Fixed257CanonicalFibre
open Finset
set_option maxRecDepth 4096
/-- Apply the cutoff to the actual descendants in the original supply
equation. The selected prime-index factor is specified by its exact value. -/
theorem canonical_prime_width {P : Finset ℕ} {a e F l W : ℕ} (hl : 0 < l) (he : 0 < e)
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1)
    (form : 257*F=2^(8*l)+1) (df : F∣2^a+1) (odd : ¬2∣F) (away : ¬257∣F)
    (wide : ((descendants P F).filter (fun p => 4∣p+1)).card ≤ W) :
    2^(8*l) ≤ FixedWideBinarySlice.cap (2*(W+e)+1) (257^(e+1)) := by
  classical
  let T := descendants P F
  let C := ∑p∈T,(p+1).factorization 257
  let S := ∑p∈T,(p+1).factorization 2
  have hz : Nat.Prime 257 := by norm_num
  have pp : ∀ p∈P,p.Prime ∧ p≠2 := fun p h => ⟨(pr p h).1,(pr p h).2.1⟩
  have sub : T⊆P := filter_subset _ _
  have hcore (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {q : ℕ} (qd : ¬q∣257) : q∉({257}:Finset ℕ) := by
    intro mem
    exact qd (mem_singleton.mp mem ▸ dvd_refl _)
  obtain ⟨shift,_,unique,_,_,square,_,_⟩ := OriginalSupply.facts pp hcore bal
  have closed (q : ℕ) (hp : q.Prime) (h2 : q≠2) (no : ¬q∣257)
      (p : ℕ) (h : p∈T) (dv : q∣p+1) : q∈T := by
    have hq := shift q hp h2 (excl no) p (sub h) dv
    obtain ⟨hpP,r,hr,div,path⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hq,r,hr,div,path.tail ⟨hpP,hq,dv⟩⟩
  have total := all_charge pr bal he seed
  have charge : C ≤ e := by
    have cmp := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 257)
      sub (fun _ _ _ => Nat.zero_le _)
    dsimp [C]
    omega
  have marker : (T.filter (fun p => ¬Nat.Coprime 257 (p+1))).card ≤ C := by
    let V := T.filter (fun p => ¬Nat.Coprime 257 (p+1))
    have one (p : ℕ) (h : p∈V) : 1 ≤ (p+1).factorization 257 := by
      apply hz.factorization_pos_of_dvd (by omega)
      exact Classical.not_not.mp (fun no => (mem_filter.mp h).2 (hz.coprime_iff_not_dvd.mpr no))
    calc
      _ = ∑ _p ∈ V, 1 := by simp [V]
      _ ≤ ∑ p∈V, (p+1).factorization 257 := sum_le_sum one
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have upper : (∏p∈T,factor p) < 2 := (Finset.prod_le_prod_of_subset_of_one_le (f:=factor) sub
    (fun p _ => div_nonneg (add_nonneg (Nat.cast_nonneg p) zero_le_one) (Nat.cast_nonneg p))
    (fun p hp _ => (factor_gt (pr p hp).1).le)).trans_lt
      (full_mass (fun p hp => (pr p hp).1) bal)
  have mass := euler_mass pr bal df odd away
  change (∏p∈T,factor p) = (2:ℚ)^S*257^C / F at mass
  have f0 : (F:ℚ) ≠ 0 := by exact_mod_cast (show F≠0 from fun h => odd (h ▸ dvd_zero 2))
  have cancel :=  (div_eq_iff f0).mp mass.symm
  have frm : (257:ℚ)*F = 2^(8*l)+1 := by exact_mod_cast form
  apply FixedWideBinarySlice.prime_fibre_width (S:=S) (C:=C) hl
    (fun p h => pp p (sub h)) closed
    (fun r hr p hp q hq => unique r (pr r (sub hr)).1 (pr r (sub hr)).2.1
      (by simpa using (pr r (sub hr)).2.2) p (sub hp) q (sub hq))
    (fun r rp r2 rd p hp => square r rp r2 (excl rd) p (sub hp))
    wide (marker.trans charge) charge upper
  change ((2:ℚ)^(8*l)+1)*(∏p∈T,factor p) = _
  rw [← frm,pow_succ]
  linear_combination 257*cancel.symm
#print axioms canonical_prime_width
end Fixed257CanonicalFibre
namespace Fixed257CanonicalFibre
open Finset
/-- In the prime-size cutoff count only the 7 modulo 8 primes of the
selected component. The charge bounds every other wide vertex except for
at most one per residue class modulo 3. -/
theorem prime_width_seven {P : Finset ℕ} {a e F l W : ℕ} (hl : 0 < l) (he : 0 < e)
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1)
    (form : 257*F=2^(8*l)+1) (df : F∣2^a+1) (odd : ¬2∣F) (away : ¬257∣F)
    (seven : ((descendants P F).filter (fun p => p%8=7)).card ≤ W) :
    2^(8*l) ≤ FixedWideBinarySlice.cap (2*((W+e+2)+e)+1) (257^(e+1)) := by
  classical
  let T := descendants P F
  let M := P.filter (fun p => 257∣p+1)
  let U := P.filter (fun p => p%8=3 ∧ ¬257∣p+1)
  let V := T.filter (fun p => p%8=7)
  have hz : Nat.Prime 257 := by norm_num
  have pp : ∀ p∈P,p.Prime ∧ p≠2 := fun p h => ⟨(pr p h).1,(pr p h).2.1⟩
  have hcore (q : ℕ) (hq : q.Prime) (h : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow h))
  obtain ⟨shift,_,own,_,_,_,_,_⟩ := OriginalSupply.facts pp hcore bal
  have few : U.card ≤ 3 := Fixed257Width.distinct_residues (fun p h => (pr p h).1)
    (fun r hp h2 h257 => shift r hp h2 (by simpa using h257))
    (fun r hr => own r (pr r hr).1 (pr r hr).2.1 (by simpa using (pr r hr).2.2))
  have total := all_charge pr bal he seed
  have spent : M.card ≤ ∑p∈P,(p+1).factorization 257 := by
    calc
      _ = ∑ _p∈M, 1 := by simp
      _ ≤ ∑p∈M,(p+1).factorization 257 := sum_le_sum fun p hp =>
        hz.factorization_pos_of_dvd (Nat.succ_ne_zero p) (mem_filter.mp hp).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have sub : T ⊆ P := filter_subset _ _
  have cover : T.filter (fun p => 4∣p+1) ⊆ (V ∪ U) ∪ M := by
    intro p hp
    obtain ⟨ht,d⟩ := mem_filter.mp hp
    by_cases pay : 257∣p+1
    · exact mem_union_right _ (mem_filter.mpr ⟨sub ht,pay⟩)
    apply mem_union_left
    by_cases seven : p%8=7
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,seven⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨sub ht,by omega,pay⟩)
  apply canonical_prime_width hl he pr bal seed form df odd away
  change (T.filter (fun p => 4∣p+1)).card ≤ W+e+2
  have all := (card_le_card cover).trans (card_union_le _ _)
  have sides := card_union_le V U
  change V.card ≤ W at seven
  omega
#print axioms prime_width_seven
end Fixed257CanonicalFibre

namespace Fixed257CanonicalFibre
open Finset
theorem prime_width_thirty_two {P : Finset ℕ} {a e F l W : ℕ} (hl : 0 < l) (he : 0 < e)
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1)
    (form : 257*F=2^(8*l)+1) (df : F∣2^a+1) (odd : ¬2∣F) (away : ¬257∣F)
    (high : ((descendants P F).filter (fun p => 32∣p+1)).card ≤ W) :
    2^(8*l) ≤ FixedWideBinarySlice.cap (2*((14*W+14*e+63)+e)+1) (257^(e+1)) := by
  classical
  let T := descendants P F
  let C := ∑p∈T,(p+1).factorization 257
  let S := ∑p∈T,(p+1).factorization 2
  have hz : Nat.Prime 257 := by norm_num
  have pp : ∀ p∈P,p.Prime ∧ p≠2 := fun p h => ⟨(pr p h).1,(pr p h).2.1⟩
  have sub : T⊆P := filter_subset _ _
  have hcore (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have excl {q : ℕ} (qd : ¬q∣257) : q∉({257}:Finset ℕ) := by
    intro mem
    exact qd (mem_singleton.mp mem ▸ dvd_refl _)
  obtain ⟨shift,_,unique,_,_,square,_,_⟩ := OriginalSupply.facts pp hcore bal
  have closed (q : ℕ) (hp : q.Prime) (h2 : q≠2) (no : ¬q∣257)
      (p : ℕ) (h : p∈T) (dv : q∣p+1) : q∈T := by
    have hq := shift q hp h2 (excl no) p (sub h) dv
    obtain ⟨hpP,r,hr,div,path⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hq,r,hr,div,path.tail ⟨hpP,hq,dv⟩⟩

  let D := fun p : ℕ => T.filter (fun r => r∣p+1)
  let b := fun p : ℕ => (p+1).factorization 2
  let c := fun p : ℕ => (p+1).factorization 257
  have positive (p : ℕ) (hp : p∈T) : 0 < b p := by
    apply Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p)
    have parity := (pr p (sub hp)).1.odd_of_ne_two (pr p (sub hp)).2.1
    obtain ⟨k,h⟩ := parity
    omega
  have inside (p : ℕ) (_ : p∈T) : D p ⊆ T := filter_subset _ _
  have own : (T:Set ℕ).PairwiseDisjoint D := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r hr hs
    have rt := sub (mem_filter.mp hr).1
    exact ne (unique r (pr r rt).1 (pr r rt).2.1 (by simpa using (pr r rt).2.2)
      p (sub hp) q (sub hq) (mem_filter.mp hr).2 (mem_filter.mp hs).2)
  have shifts (p : ℕ) (hp : p∈T) : p+1=2^(b p)*257^(c p)*∏q∈D p,q := by
    apply grouped (Nat.succ_ne_zero p) (fun q h => pr q (sub (mem_filter.mp h).1))
    · intro q qp q2 q257
      have noq : ¬q∣257 := fun h => q257 ((Nat.prime_dvd_prime_iff_eq qp hz).mp h)
      exact ⟨fun dv => mem_filter.mpr ⟨closed q qp q2 noq p hp dv,dv⟩,fun h => (mem_filter.mp h).2⟩
    · intro q h
      have pq := pr q (sub (mem_filter.mp h).1)
      simpa only [pow_two] using square q pq.1 pq.2.1 (by simpa using pq.2.2) p (sub hp)
  have result := WideThreePotential.width_unconditional T D b c (fun p h => (pr p (sub h)).1)
    positive shifts inside own
  have dvd_pow (k p : ℕ) : k ≤ b p ↔ 2^k ∣ p+1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).symm
  have hi : (T.filter (fun p => 5≤b p)).card ≤ W := by
    convert high using 1
    exact congrArg Finset.card (filter_congr (fun p _ => dvd_pow 5 p))
  have count : (T.filter (fun p => c p≠0)).card ≤ e := by
    have total := all_charge pr bal he seed
    calc
      _ = ∑ _p ∈ T.filter (fun p => c p≠0), 1 := by simp
      _ ≤ ∑ p∈T.filter (fun p => c p≠0), c p := sum_le_sum fun p h => Nat.pos_of_ne_zero (mem_filter.mp h).2
      _ ≤ ∑ p∈P, c p := sum_le_sum_of_subset_of_nonneg (fun _ h => sub (mem_filter.mp h).1) (fun _ _ _ => Nat.zero_le _)
      _ ≤ e := by dsimp [c]; omega
  apply canonical_prime_width hl he pr bal seed form df odd away
  have eq : T.filter (fun p => 4∣p+1) = T.filter (fun p => 2≤b p) :=
    filter_congr (fun p _ => (dvd_pow 2 p).symm)
  change (T.filter (fun p => 4∣p+1)).card ≤ 14*W+14*e+63
  rw [eq]
  omega
#print axioms prime_width_thirty_two
end Fixed257CanonicalFibre

namespace Fixed257Label
/-- Every divisor of the odd binary coexponent has the exact 257-free
factor required by the prime-index width cutoff. -/
theorem factor_spec {m l : ℕ} (hm : Odd m) (hl : l∣m)
    (seed : (2^(8*m)+1).factorization 257=1) :
    let F := (2^(8*l)+1)/257
    257*F=2^(8*l)+1 ∧ F∣2^(8*m)+1 ∧ ¬2∣F ∧ ¬257∣F := by
  obtain ⟨k,rfl⟩ := hl
  obtain ⟨ol,ok⟩ := Nat.odd_mul.mp hm
  have z : 257 ∣ 2^(8*l)+1 := by
    simpa only [pow_mul,show (2:ℕ)^8=256 by decide,one_pow] using ol.nat_add_dvd_pow_add_pow 256 1
  have lift : 2^(8*l)+1 ∣ 2^(8*(l*k))+1 := by
    simpa only [← Nat.mul_assoc,pow_mul,one_pow] using ok.nat_add_dvd_pow_add_pow ((2:ℕ)^(8*l)) 1
  let F := (2^(8*l)+1)/257
  have form : 257*F=2^(8*l)+1 := Nat.mul_div_cancel' z
  have df : F∣2^(8*(l*k))+1 := (form ▸ dvd_mul_left F 257).trans lift
  have h2 : 2∣2^(8*(l*k)) := dvd_pow_self _ (Nat.mul_ne_zero (by decide) hm.pos.ne')
  refine ⟨form,df,fun h => ?_,fun h => ?_⟩
  · have := h.trans df
    omega
  · have twice : 257^2 ∣ 2^(8*(l*k))+1 := by
      apply Dvd.dvd.trans _ lift
      rw [← form,pow_two]
      exact Nat.mul_dvd_mul_left _ h
    have hz : Nat.Prime 257 := by norm_num
    have bad : 2 ≤ (2^(8*(l*k))+1).factorization 257 :=
      (hz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp twice
    rw [seed] at bad
    omega
#print axioms factor_spec
end Fixed257Label

namespace Fixed257CanonicalFibre
open Finset
/-- For every divisor of the binary coexponent, use its actual quotient
factor. The only remaining fibre hypothesis counts shifts divisible by 32. -/
theorem divisor_width_thirty_two {m e l W : ℕ} {P : Finset ℕ}
    (hm : Odd m) (hl : l ∣ m) (he : 0 < e)
    (pr : ∀ p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (seed : (2^(8*m)+1).factorization 257=1)
    (count : ((descendants P ((2^(8*l)+1)/257)).filter (fun p => 32 ∣ p+1)).card ≤ W) :
    2^(8*l) ≤ FixedWideBinarySlice.cap (2*((14*W+14*e+63)+e)+1) (257^(e+1)) := by
  obtain ⟨form,df,odd,away⟩ := Fixed257Label.factor_spec hm hl seed
  exact prime_width_thirty_two (Nat.pos_of_dvd_of_pos hl hm.pos) he pr bal seed form df odd away count
#print axioms divisor_width_thirty_two
end Fixed257CanonicalFibre
