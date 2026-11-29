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



namespace GeneralCoreMarkBudget
open Finset

/-- Every noncoprime shift supplies a separate factor of the fixed odd core. -/
theorem power_le {P : Finset ℕ} {K K' a : ℕ} (pos : 0 < K) (odd : Odd K)
    (pr : ∀ p ∈ P, Nat.Prime p) (outside : ∀ p ∈ P, ¬p ∣ K)
    (balance : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*(∏ p∈P,p)) :
    2^(P.filter (fun p => ¬ Nat.Coprime K (p+1))).card ≤ K := by
  let M := P.filter (fun p => ¬ Nat.Coprime K (p+1))
  let F := fun p : ℕ => Nat.gcd K (p+1)
  let G := ∏ p ∈ M, F p
  have sub : M ⊆ P := Finset.filter_subset _ _
  have every (p : ℕ) (hp : p ∈ M) : 2 ≤ F p := by
    have notone : F p ≠ 1 := (Finset.mem_filter.mp hp).2
    have hpos : 0 < F p := Nat.gcd_pos_of_pos_left _ pos
    omega
  have lower : 2^M.card ≤ G := by
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod (fun (_ : ℕ) _ => Nat.zero_le 2) every)
  have shift : G ∣ ∏ p∈P, (p+1) :=
    (Finset.prod_dvd_prod_of_dvd (s:=M) F (fun p => p+1)
      (fun p _ => Nat.gcd_dvd_right K (p+1))).trans
      (Finset.prod_dvd_prod_of_subset M P (fun p => p+1) sub)
  have rhs := dvd_mul_of_dvd_right shift ((2^a+1)*K')
  rw [balance] at rhs
  have copProd : Nat.Coprime K (∏ p∈P,p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => ((pr p hp).coprime_iff_not_dvd.mpr (outside p hp)).symm
  have cop {b : ℕ} (h : Nat.Coprime K b) : Nat.Coprime G b :=
    Nat.coprime_prod_left_iff.mpr fun p _ => h.coprime_dvd_left (Nat.gcd_dvd_left K (p+1))
  have rhs' := (cop copProd).dvd_of_dvd_mul_right rhs
  have dk : G ∣ K := (cop ((Nat.coprime_two_right.mpr odd).pow_right (a+1))).dvd_of_dvd_mul_left rhs'
  exact lower.trans (Nat.le_of_dvd pos dk)

theorem card_lt {P : Finset ℕ} {K K' a : ℕ} (pos : 0 < K) (odd : Odd K)
    (pr : ∀ p ∈ P, Nat.Prime p) (outside : ∀ p ∈ P, ¬p ∣ K)
    (balance : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*(∏ p∈P,p)) :
    (P.filter (fun p => ¬ Nat.Coprime K (p+1))).card < K :=
  (Nat.lt_pow_self (by decide : 1<2)).trans_le (power_le pos odd pr outside balance)

#print axioms power_le
#print axioms card_lt

end GeneralCoreMarkBudget
namespace FixedOddCore
open Finset FixedWideBinarySlice

/-- At fixed odd core K, a bound on the number of ordinary primes p≡3 mod 4
bounds the binary component. This permits arbitrary dyadic valuations. -/
theorem fixed_odd_core {a K V W : ℕ} {P : Finset ℕ} (ha : 0<a)
    (odd : Odd K) (vp : 0<V)
    (pr : ∀ p∈P, p.Prime ∧ p≠2) (out : ∀ p∈P, ¬p∣K)
    (bal : (2^a+1)*V*(∏p∈P,(p+1))=2^(a+1)*K*(∏p∈P,p))
    (wide : (P.filter (fun p => 4∣p+1)).card ≤ W) :
    2^a ≤ cap (2*(W+K)+1) V := by
  have pos : 0<K := odd.pos
  have supp (r : ℕ) (rp : r.Prime) (rk : r∣K) :=
    Nat.mem_primeFactors.mpr ⟨rp,rk,pos.ne'⟩
  obtain ⟨cl,_,un,_,_,sq,_,_⟩ := OriginalSupply.facts (N:=K.primeFactors) pr supp bal
  have away (r : ℕ) (h : ¬r∣K) : r∉K.primeFactors := fun mem => h (Nat.dvd_of_mem_primeFactors mem)
  have marked := GeneralCoreMarkBudget.card_lt pos odd (fun p hp => (pr p hp).1) out bal
  apply wide_prime_cutoffCore (P:=P) (K:=K) (B:=V) (A:=2*K)
    ha pr (fun r rp r2 no => cl r rp r2 (away r no))
    (fun r hr => un r (pr r hr).1 (pr r hr).2 (away r (out r hr)))
    (fun r rp r2 no => sq r rp r2 (away r no)) wide marked.le vp le_rfl
  have raw := congrArg (fun z : ℕ => (z:ℚ)) bal
  have den : (∏p∈P,(p:ℚ))≠0 := prod_ne_zero_iff.mpr
    (fun p hp => by exact_mod_cast (pr p hp).1.ne_zero)
  push_cast at raw ⊢
  rw [Finset.prod_div_distrib]
  rw [pow_succ'] at raw
  field_simp [den]
  linear_combination raw

#print axioms fixed_odd_core

-- split_core_sum is from the public reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.
theorem split_core_sum {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hne : ¬ 2 ∣ c := by obtain ⟨t, ht⟩ := hc; omega
  have hout : 2 ∉ c.primeFactors := fun h => hne (Nat.dvd_of_mem_primeFactors h)
  have h2pow : 2 ^ a ≠ 0 := (Nat.two_pow_pos a).ne'
  have hs : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2pow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two]
    exact Finset.singleton_union ..
  have h2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2pow hc.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hne, Nat.add_zero]
  rw [hs, Finset.prod_insert hout, h2]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : q ≠ 2 := fun he => hout (he ▸ hq)
  rw [Nat.factorization_mul h2pow hc.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, Nat.zero_add]



/-- The fixed-W slice of the accepted R2.H2 set is finite. -/
theorem fixed_width_slice (c W : ℕ) (odd : Odd c) :
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               (S.filter (fun p => 4∣p+1)).card ≤ W ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite := by
  let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  apply (Set.finite_Iic (cap (2*(W+c)+1) V)).subset
  intro a mem
  obtain ⟨ha,S,_,rangeS,prs,wide,eq⟩ := mem
  have prime (p : ℕ) (hp : p∈S) : p.Prime ∧ p≠2 := by
    have lo := (Finset.mem_Icc.mp (rangeS hp)).1
    exact ⟨(prs p hp).1,by omega⟩
  have out (p : ℕ) (hp : p∈S) : ¬p∣c := fun d => (prs p hp).2 (dvd_mul_of_dvd_right d _)
  have vp : 0<V := Finset.prod_pos fun q _ => by positivity
  have core := split_core_sum (a:=a) (by omega) odd
  rw [core] at eq
  have bal : (2^a+1)*V*(∏p∈S,(p+1))=2^(a+1)*c*(∏p∈S,p) := by
    simpa only [V,add_comm 1, pow_succ', Nat.mul_assoc] using eq
  have bound := fixed_odd_core (by omega : 0<a) odd vp prime out bal wide
  exact (Nat.lt_pow_self (by decide : 1<2)).le.trans bound

#print axioms fixed_width_slice
end FixedOddCore
