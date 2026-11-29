import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace FermatTreeEleven

private theorem modTable : ∀ u : Fin 11, u.val≠0 → ∃t : Fin 9,
    (1+2^(t.val+1)*u.val)%11=0 ∨ (2+2^(t.val+1)*u.val)%11=0 := by decide +kernel

/-- A prime set forbidding both 11 and its consumption cannot carry
eight consecutive one-child, uncharged shifts down from 1+512u. -/
theorem missing_half {P : Finset ℕ} {u : ℕ} (root : 1+512*u∈P)
    (nonzero : u%11≠0) (avoid : ∀ p∈P, ¬11∣p ∧ ¬11∣p+1) :
    ∃t : ℕ, 1≤t ∧ t≤8 ∧ 1+2^(t+1)*u∈P ∧ 1+2^t*u∉P := by
  obtain ⟨w,wa⟩ := modTable ⟨u%11,Nat.mod_lt _ (by decide)⟩ nonzero
  have bad : 11∣1+2^(w.val+1)*u ∨ 11∣(1+2^(w.val+1)*u)+1 := by
    have tr (x a : ℕ) : (x+a*u)%11 = (x+a*(u%11))%11 := by
      rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod x (a*(u%11)),Nat.mul_mod a (u%11),Nat.mod_mod]
    rcases wa with h|h
    · exact Or.inl (Nat.dvd_of_mod_eq_zero ((tr _ _).trans h))
    · right
      rw [show 1+2^(w.val+1)*u+1=2+2^(w.val+1)*u by omega]
      exact Nat.dvd_of_mod_eq_zero ((tr _ _).trans h)
  by_contra! no
  have occupied (j : ℕ) (hj : j≤8) : 1+2^(9-j)*u∈P := by
    induction j with
    | zero => exact root
    | succ j ih =>
      have h := ih (by omega)
      have tpos : 1≤9-(j+1) := by omega
      have tmax : 9-(j+1)≤8 := by omega
      exact no _ tpos tmax (by simpa only [show 9-(j+1)+1=9-j by omega] using h)
  have present := occupied (8-w.val) (by omega)
  rw [show 9-(8-w.val)=w.val+1 by omega] at present
  exact bad.elim (avoid _ present).1 (avoid _ present).2

private theorem first_missing_half {P : Finset ℕ} {u : ℕ} (root : 1+512*u∈P)
    (nonzero : u%11≠0) (avoid : ∀ p∈P, ¬11∣p ∧ ¬11∣p+1) :
    ∃t : ℕ, 1≤t ∧ t≤8 ∧ (∀d, t<d → d≤9 → 1+2^d*u∈P) ∧ 1+2^t*u∉P := by
  obtain ⟨t,ht,hi,_,miss⟩ := missing_half root nonzero avoid
  have ex : ∃j : ℕ, j≤8 ∧ 1+2^(9-j)*u∉P :=
    ⟨9-t, by omega, by simpa only [show 9-(9-t)=t by omega] using miss⟩
  let j := Nat.find ex
  have jj : j≤8 ∧ 1+2^(9-j)*u∉P := Nat.find_spec ex
  have pos : 0<j := by
    by_contra! h
    have eq : j=0 := by omega
    exact jj.2 (by rw [eq]; exact root)
  refine ⟨9-j,by omega,by omega,?_,jj.2⟩
  intro d lower upper
  by_contra absent
  have bad : 9-d≤8 ∧ 1+2^(9-(9-d))*u∉P :=
    ⟨by omega, by simpa only [show 9-(9-d)=d by omega] using absent⟩
  have minimal : j≤9-d := Nat.find_min' ex bad
  omega

/-- At the first missing half, the dying unary chain either spends a
copy of z or splits into two distinct simple odd prime children. -/
theorem charge_or_branch {P : Finset ℕ} {z u : ℕ} (upos : 0<u)
    (root : 1+512*u∈P) (nonzero : u%11≠0)
    (avoid : ∀ p∈P, ¬11∣p ∧ ¬11∣p+1)
    (closed : ∀q∈P, ∀r : ℕ,r.Prime → r≠2 → r≠z → r∣q+1 → r∈P)
    (simple : ∀q∈P, ∀r : ℕ,r.Prime → r≠2 → r≠z → ¬r*r∣q+1) :
    ∃ t : ℕ, 1≤t ∧ t≤8 ∧ (∀d, t<d → d≤9 → 1+2^d*u∈P) ∧ let q:=1+2^(t+1)*u
      q∈P ∧ (z∣q+1 ∨ ∃r∈P,∃s∈P,r≠s ∧ r.Prime ∧ s.Prime ∧ r*s∣q+1) := by
  obtain ⟨t,ht,hi,priorNodes,miss⟩ := first_missing_half root nonzero avoid
  have hq := priorNodes (t+1) (by omega) (by omega)
  refine ⟨t,ht,hi,priorNodes,hq,?_⟩
  let v := 1+2^t*u
  let q := 1+2^(t+1)*u
  have edge : q+1=2*v := by dsimp [q,v]; rw [pow_succ]; ring
  have vpos : 1<v := by dsimp [v]; have hh : 0<2^t*u := Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) upos; omega
  have not2 : ¬2∣v := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    simp [v,hb,pow_succ,Nat.mul_mod,Nat.add_mod,Nat.dvd_iff_mod_eq_zero]
  by_cases hz : z∣q+1
  · exact Or.inl hz
  right
  obtain ⟨r,rp,rv⟩ := Nat.exists_prime_and_dvd vpos.ne'
  have vd : v∣q+1 := edge ▸ dvd_mul_left v 2
  have rd := rv.trans vd
  have r2 : r≠2 := fun h => not2 (h ▸ rv)
  have rz : r≠z := fun h => hz (h ▸ rd)
  have rm := closed q hq r rp r2 rz rd
  obtain ⟨c,hc⟩ := rv
  have cne : c≠1 := by
    rintro rfl
    have veq : v=r := by simpa using hc
    apply miss
    change v∈P
    rw [veq]
    exact rm
  obtain ⟨s,sp,sc⟩ := Nat.exists_prime_and_dvd cne
  have pair : r*s∣v := hc ▸ Nat.mul_dvd_mul_left r sc
  have sv : s∣v := (dvd_mul_left s r).trans pair
  have sd := sv.trans vd
  have s2 : s≠2 := fun h => not2 (h ▸ sv)
  have sz : s≠z := fun h => hz (h ▸ sd)
  have sm := closed q hq s sp s2 sz sd
  have diff : r≠s := by
    rintro rfl
    exact simple q hq r rp r2 rz (pair.trans vd)
  exact ⟨r,rm,s,sm,diff,rp,sp,pair.trans vd⟩

#print axioms charge_or_branch
end FermatTreeEleven

namespace FermatElevenWitness

private theorem oneModFactor (w : ℕ) : w≠0 → w%11≠1 →
    ∃p : ℕ, p.Prime ∧ p∣w ∧ p%11≠1 := by
  induction w using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a pp ih =>
    intro nz neq
    by_cases h : p%11=1
    · have ha : a%11≠1 := by
        intro he
        apply neq
        rw [Nat.mul_mod,h,he]
      obtain ⟨r,pr,dvd,rem⟩ := ih (fun eq => nz (by simp [eq])) ha
      exact ⟨r,pr,dvd_mul_of_dvd_right dvd _,rem⟩
    · exact ⟨p,pp,dvd_mul_right _ _,h⟩

private theorem dyadicResidue {z : ℕ} (hz : z=17 ∨ z=257) (i : ℕ) :
    let x := z^(2^(i+1))%11
    x=3 ∨ x=4 ∨ x=5 ∨ x=9 := by
  induction i with
  | zero => rcases hz with rfl|rfl <;> decide
  | succ i ih =>
    dsimp only at ih ⊢
    rw [pow_succ 2 (i+1),pow_mul,Nat.pow_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

theorem distinguished_root {z k : ℕ} (hz : z=17 ∨ z=257) (hk : 8≤k) :
    ∃p u : ℕ, p.Prime ∧ p∣z^(2^k)+1 ∧ p=1+512*u ∧ 0<u ∧ u%11≠0 := by
  let b := z^(2^k)
  have oddz : z%2=1 := by rcases hz with rfl|rfl <;> decide
  have bmod : b%2=1 := by dsimp [b]; rw [Nat.pow_mod,oddz,one_pow]; decide
  let w := (b+1)/2
  have split : b+1=2*w := by dsimp [w]; omega
  have bfour : b%4=1 := by
    have za : z%4=1 := by rcases hz with rfl|rfl <;> decide
    dsimp [b]; rw [Nat.pow_mod,za,one_pow]; decide
  have oddw : ¬2∣w := by omega
  have wrem : w%11≠1 := by
    intro hh
    have hbb := dyadicResidue hz (k-1)
    dsimp only at hbb
    rw [show k-1+1=k by omega] at hbb
    change b%11=3 ∨ b%11=4 ∨ b%11=5 ∨ b%11=9 at hbb
    omega
  obtain ⟨p,pp,pw,prem⟩ := oneModFactor w (by omega) wrem
  have pd : p∣b+1 := split ▸ dvd_mul_of_dvd_right pw 2
  have p2 : p≠2 := fun he => oddw (he ▸ pw)
  obtain ⟨v,veq⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 pd
  have val : k+1=9+(k-8) := by omega
  rw [val,pow_add] at veq
  let u := v*2^(k-8)
  have pval : p=1+512*u := by dsimp [u]; rw [veq]; ring
  have upos : 0<u := by have := pp.one_lt; omega
  refine ⟨p,u,pp,pd,pval,upos,?_⟩
  intro h
  apply prem
  rw [pval,Nat.add_mod,Nat.mul_mod,h]

#print axioms distinguished_root
end FermatElevenWitness

namespace FermatTreeEleven

/-- The first Fermat fibre of either repeated seed contains a root whose
initial chain either consumes z or branches into two simple primes. -/
theorem fermat_charge_or_branch {P : Finset ℕ} {z k : ℕ}
    (hz : z=17 ∨ z=257) (hk : 8≤k)
    (inP : ∀p : ℕ, p.Prime → p≠2 → p∣z^(2^k)+1 → p∈P)
    (avoid : ∀ p∈P, ¬11∣p ∧ ¬11∣p+1)
    (closed : ∀q∈P, ∀r : ℕ,r.Prime → r≠2 → r≠z → r∣q+1 → r∈P)
    (simple : ∀q∈P, ∀r : ℕ,r.Prime → r≠2 → r≠z → ¬r*r∣q+1) :
    ∃p u t : ℕ, p.Prime ∧ p∣z^(2^k)+1 ∧ p∈P ∧ p=1+512*u ∧
      1≤t ∧ t≤8 ∧ (∀d, t<d → d≤9 → 1+2^d*u∈P) ∧ let q:=1+2^(t+1)*u
        q∈P ∧ (z∣q+1 ∨ ∃r∈P,∃s∈P,r≠s ∧ r.Prime ∧ s.Prime ∧ r*s∣q+1) := by
  obtain ⟨p,u,pp,pd,pval,upos,urem⟩ :=
    FermatElevenWitness.distinguished_root hz hk
  have pm:=inP p pp (by omega) pd
  have start : 1+512*u∈P := pval ▸ pm
  obtain ⟨t,ht,hi,branch⟩ := charge_or_branch upos start urem avoid closed simple
  exact ⟨p,u,t,pp,pd,pm,pval,ht,hi,branch⟩

#print axioms fermat_charge_or_branch
end FermatTreeEleven

set_option maxHeartbeats 1200000

namespace BinaryFermatEightStep

/-- An uncharged unary downward edge to its (odd) child. -/
def Step (q r : ℕ) : Prop := Odd r ∧ ∃ k : ℕ, q+1=2^k*r

def F (m : ℕ) : ℕ := (256^m+1)/257

private theorem exact_F {m : ℕ} (hm : Odd m) : 257*F m=256^m+1 := by
  have d : 257∣256^m+1 := by simpa using hm.nat_add_dvd_pow_add_pow 256 1
  exact Nat.mul_div_cancel' d

private theorem unique_child {q r s : ℕ} (hr : Step q r) (hs : Step q s) : r=s := by
  obtain ⟨orr,k,hk⟩ := hr
  obtain ⟨oss,j,hj⟩ := hs
  have commute : 2^k*r=2^j*s := hk.symm.trans hj
  apply Nat.dvd_antisymm
  · apply (orr.coprime_two_right.pow_right j).dvd_of_dvd_mul_left
    rw [←commute]
    exact dvd_mul_left r _
  · apply (oss.coprime_two_right.pow_right k).dvd_of_dvd_mul_left
    rw [commute]
    exact dvd_mul_left s _

private theorem half_child (d u : ℕ) :
    Step (1+2^(d+2)*u) (1+2^(d+1)*u) := by
  refine ⟨⟨2^d*u,?_⟩,1,?_⟩ <;> simp only [pow_succ] <;> ring

private theorem block {x : ℕ→ℕ} {u f : ℕ} (start : x 0=1+256*u)
    (relation : u+1=256*f) (oddF : Odd f)
    (step : ∀i<8,Step (x i) (x (i+1))) : x 8=f := by
  have follow (i d : ℕ) (hi : i<8) (eq : x i=1+2^(d+2)*u) :
      x (i+1)=1+2^(d+1)*u :=
    unique_child (step i hi) (eq ▸ half_child d u)
  have e1 := follow 0 6 (by decide) start
  have e2 := follow 1 5 (by decide) e1
  have e3 := follow 2 4 (by decide) e2
  have e4 := follow 3 3 (by decide) e3
  have e5 := follow 4 2 (by decide) e4
  have e6 := follow 5 1 (by decide) e5
  have e7 := follow 6 0 (by decide) e6
  have last : Step (x 7) f := by
    refine ⟨oddF,9,?_⟩
    change x 7=1+2*u at e7
    rw [e7]
    change 1+2*u+1=512*f
    omega
  exact unique_child (step 7 (by decide)) last

/-- Exactly eight pure edges under the first Fermat quotient lower its
odd exponent by two. There is no hypothesis on how large the root is. -/
theorem fermat_eight {x : ℕ→ℕ} {t : ℕ} (ht : Odd t) (start : x 0=F (t+2))
    (step : ∀i<8,Step (x i) (x (i+1))) : x 8=F t := by
  have ht' := Nat.odd_iff.mp ht
  have second := exact_F (Nat.odd_iff.mpr (by omega : (t+2)%2=1))
  rw [pow_add,show (256:ℕ)^2=65536 by decide] at second
  have first := exact_F ht
  have evenpower : 256^t%2=0 := by
    cases t with
    | zero => simp at ht'
    | succ t => rw [pow_succ,Nat.mul_mod]; simp
  have oddF : Odd (F t) := Nat.odd_iff.mpr (by omega)
  let u := 256*F t-1
  have ru : u+1=256*F t := by dsimp [u]; omega
  have fv : F (t+2)=1+256*u := by omega
  exact block (x:=x) (u:=u) (f:=F t) (start.trans fv) ru oddF step

theorem forbidden_97 {t : ℕ} (ht : Odd t) (h3 : 3∣t) : 97∣F t := by
  obtain ⟨k,hk⟩ := h3
  have om := Nat.odd_iff.mp ht
  have ko : Odd k := Nat.odd_iff.mpr (by omega)
  have inc : 256^3+1∣256^t+1 := by
    rw [hk,pow_mul (256 : ℕ) 3 k]
    simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow ((256 : ℕ)^3) 1
  have large := (show 97∣256^3+1 by decide).trans inc
  rw [←exact_F ht] at large
  exact (show Nat.Coprime 97 257 by decide).dvd_of_dvd_mul_left large

/-- Every odd exponent m≥3 forces an interruption amongst the first sixteen
edges. For 3|m the starting value is already forbidden. For m≡2 mod 3
the first eight edges suffice. F(1)=1 is not a prime starting vertex. -/
theorem no_sixteen_pure {x : ℕ→ℕ} {m : ℕ} (hm : Odd m) (hm3 : 3≤m)
    (start : x 0=F m) (avoid : ∀i≤16,¬97∣x i)
    (steps : ∀i<16,Step (x i) (x (i+1))) : False := by
  by_cases m3 : 3∣m
  · exact avoid 0 (by decide) (start ▸ forbidden_97 hm m3)
  have om := Nat.odd_iff.mp hm
  have ot : Odd (m-2) := Nat.odd_iff.mpr (by omega)
  have one : x 8=F (m-2) := fermat_eight ot (by simpa only [show m-2+2=m by omega] using start)
    (fun i hi => steps i (by omega))
  by_cases two : 3∣m-2
  · exact avoid 8 (by decide) (one ▸ forbidden_97 ot two)
  have ou : Odd (m-4) := Nat.odd_iff.mpr (by omega)
  have two' : x 16=F (m-4) := fermat_eight (x:=fun i=>x (8+i)) ou
    (by simpa only [Nat.add_zero,show m-4+2=m-2 by omega] using one)
    (fun i hi => steps (8+i) (by omega))
  have eqmod := Nat.mod_add_div m 3
  have mrem := Nat.mod_lt m (by decide : 0<3)
  have div4 : 3∣m-4 := by
    by_cases rem : m%3=1
    · exact ⟨m/3-1, by omega⟩
    · by_cases zero : m%3=0
      · exact (m3 (Nat.dvd_of_mod_eq_zero zero)).elim
      · exact (two ⟨m/3, by omega⟩).elim
  exact avoid 16 (by decide) (two' ▸ forbidden_97 ou div4)

theorem ordinary_avoids_97 {q : ℕ} (prime : q.Prime) (squarefree : ¬7*7∣q+1) :
    ¬97∣q := by
  intro divis
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 97) prime).mp divis
  apply squarefree
  rw [←eq]
  decide

theorem small_endpoint : F 1=1 ∧ F 3=97*673 := by decide

#print axioms fermat_eight
#print axioms no_sixteen_pure
#print axioms small_endpoint
end BinaryFermatEightStep

namespace FibreByteTable

private def modulus : ℕ := 3*5*7*11*13

def good (r : ℕ) : Bool := r%3==1 && Nat.gcd r modulus==1

def pathWeights : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, w => [w]
  | fuel+1, s, r, w => w :: (List.range (9-s)).flatMap fun b =>
      let parent := (2^b*r+modulus-1)%modulus
      if b%2==1 && good parent
      then pathWeights fuel (s+b) parent (w+2^(8-(s+b)))
      else []

def choices (v s : ℕ) : List ℕ :=
  let leaf := (2^s*(256^v%modulus)+modulus-1)%modulus
  if good leaf then 0 :: pathWeights 8 s leaf (2^(8-s)) else [0]

def possibleV : List ℕ := [2,5,8,11,14]

theorem period : 256^15%modulus=1 := by decide +kernel

theorem entire_table : (possibleV.all fun v =>
    ((choices v 1).all fun x => [0,128,129,132,192,194,195,200,224,228,230,240,242,243].contains x) &&
    ((choices v 3).all fun x => [0,32,33,48].contains x))=true := by decide +kernel

theorem byte_gap : (possibleV.all fun v => (choices v 1).all fun x =>
    (choices v 3).all fun y => decide (x+y≤248 ∨ 256≤x+y))=true := by decide +kernel

#print axioms entire_table
#print axioms byte_gap
end FibreByteTable
