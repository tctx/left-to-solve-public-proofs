import RepeatedTerminalDigitObstruction

/-! The first charge layer of roots with arbitrary odd child products. -/
namespace RepeatedWeightedDigit
open Finset BinaryFibreFactorization ArithmeticFunction UniqueFactorizationMonoid
open private RepeatedTerminalDigitObstruction.kill RepeatedTerminalDigitObstruction.digit from RepeatedTerminalDigitObstruction
open private RepeatedFibreFirstDigit.product_linear from RepeatedFibreFirstDigit

def weight (R : Finset ℕ) (c u : ℕ → ℕ) (s : ℕ) : ℤ :=
  ∑p∈R, if c p=s then (u p:ℤ) else 0

theorem layer (R : Finset ℕ) (c u : ℕ → ℕ) {s m : ℕ} (pos : 0<s) (ms : m≤s)
    (lower : ∀p∈R,s≤c p) (shape : ∀p∈R,p+1=2*257^(c p)*u p) :
    ((∏p∈R,p:ℕ):ZMod (257^(m+1))) =
      (-1)^R.card * (1-2*(weight R c u s:ZMod (257^(m+1)))*257^s) := by
  classical
  let A := ZMod (257^(m+1))
  let f (p : ℕ) : ℤ := if c p=s then (u p:ℤ) else 0
  have hp (p) (h:p∈R) : (p:A)= -(1+(-2*(f p:A))*(257:A)^s) := by
    let cast : ℕ →+* A := Nat.castRingHom A
    have eq := congrArg cast (shape p h)
    rw [map_add,map_one,map_mul,map_mul,map_pow] at eq
    change (p:A)+1=2*(257:A)^c p*(u p:A) at eq
    by_cases same : c p=s
    · simp only [f,if_pos same,Int.cast_natCast] 
      rw [same] at eq
      linear_combination eq
    · have le := lower p h
      have vanish := RepeatedTerminalDigitObstruction.kill (j:=m) (n:=c p) (by omega)
      change (257:A)^(c p)=0 at vanish
      rw [vanish] at eq
      simp only [f,if_neg same,Int.cast_zero]
      linear_combination eq
  have sq : ((257:A)^s)^2=0 := by
    rw [←pow_mul]
    exact RepeatedTerminalDigitObstruction.kill (by omega)
  rw [Nat.cast_prod,Finset.prod_congr rfl hp,Finset.prod_neg,
    RepeatedFibreFirstDigit.product_linear _ _ _ sq,←Finset.mul_sum]
  simp only [weight,Int.cast_sum]
  dsimp only [f]
  ring

theorem compare {r s : ℕ} {v w : ℤ} (unit : v=1 ∨ v= -1)
    (h : (v:ZMod (257^(min r s+1)))*257^r =
      -2*(w:ZMod (257^(min r s+1)))*257^s) :
    s≤r ∧ (s<r → (257:ℤ)∣2*w) ∧ (s=r → (257:ℤ)∣v+2*w) := by
  rcases lt_trichotomy r s with lt|eq|gt
  · rw [min_eq_left lt.le,RepeatedTerminalDigitObstruction.kill lt,mul_zero] at h
    have dv := RepeatedTerminalDigitObstruction.digit v h
    rcases unit with rfl|rfl <;> norm_num at dv
  · subst s
    rw [min_self] at h
    refine ⟨le_rfl,by omega,fun _ => RepeatedTerminalDigitObstruction.digit (j:=r) _ ?_⟩
    push_cast
    linear_combination h
  · rw [min_eq_right gt.le,RepeatedTerminalDigitObstruction.kill gt,mul_zero] at h
    refine ⟨gt.le,fun _ => RepeatedTerminalDigitObstruction.digit (j:=s) _ ?_,by omega⟩
    push_cast
    linear_combination h
#print axioms layer
#print axioms compare
theorem constraint {k d s : ℕ} (odd : Odd d) (hd : 0<d) (R : Finset ℕ)
    (c u : ℕ → ℕ) (pos : 0<s) (lower : ∀p∈R,s≤c p)
    (shape : ∀p∈R,p+1=2*257^(c p)*u p)
    (same : fibre (257^(2^k)) d = ∏p∈R,p) :
    let r := 2^k*(d/radical d)
    s≤r ∧ (s<r → (257:ℤ)∣2*weight R c u s) ∧
      (s=r → (257:ℤ)∣moebius (radical d)+2*weight R c u s) := by
  classical
  let r := 2^k*(d/radical d)
  let m := min r s
  let A := ZMod (257^(m+1))
  have rp : 0<r := Nat.mul_pos (by positivity)
    (Nat.div_pos (Nat.le_of_dvd hd radical_dvd_self) (Nat.pos_of_ne_zero radical_ne_zero))
  have repr : fibre (257^(2^k)) d=fibre (257^r) (radical d) := by
    rw [fibre_radical _ hd,pow_mul]
  have head {B : Type} [CommRing B] (sq : ((257^r:ℕ):B)^2=0) :
      ((∏p∈R,p:ℕ):B)=1+(moebius (radical d):B)*(257:B)^r := by
    have h := RepeatedFibreFirstDigit.linear (A:=B)
      (lt_of_lt_of_le (by decide : 1<257) (Nat.le_pow rp)) sq (Odd.of_dvd_nat odd radical_dvd_self)
    simpa only [←repr,same,Nat.cast_pow,Nat.cast_ofNat] using h
  have even : Even R.card := by
    have z : (257:ZMod 257)=0 := by decide +kernel
    have h := head (B:=ZMod 257) (by simp [Nat.cast_pow,z,ne_of_gt rp])
    have l := layer R c u pos (m:=0) (Nat.zero_le _) lower shape
    change ((∏p∈R,p:ℕ):ZMod 257)=(-1)^R.card*(1-2*(weight R c u s:ZMod 257)*257^s) at l
    rw [h] at l
    simp [z,ne_of_gt rp,ne_of_gt pos] at l
    rcases Nat.even_or_odd R.card with good|bad
    · exact good
    · rw [bad.neg_one_pow] at l
      exact False.elim ((by decide : (1:ZMod 257)≠ -1) l)
  have sq : ((257^r:ℕ):A)^2=0 := by
    push_cast
    rw [←pow_mul]
    apply RepeatedTerminalDigitObstruction.kill
    have := min_le_left r s
    dsimp [m]; omega
  have h := head sq
  have l := layer R c u pos (min_le_right r s) lower shape
  rw [even.neg_one_pow,one_mul] at l
  have eq : (moebius (radical d):A)*257^r= -2*(weight R c u s:A)*257^s := by
    linear_combination l-h
  exact compare (moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr squarefree_radical)) eq
#print axioms constraint

/-- Even with nonterminal factors, the least charge must carry at least 128 units of weight. -/
theorem weight_floor {k d s : ℕ} (odd : Odd d) (hd : 0<d) (R : Finset ℕ)
    (c u : ℕ → ℕ) (pos : 0<s) (lower : ∀p∈R,s≤c p)
    (shape : ∀p∈R,p+1=2*257^(c p)*u p)
    (same : fibre (257^(2^k)) d = ∏p∈R,p)
    (used : 0<weight R c u s) : 128≤weight R c u s := by
  obtain ⟨le,early,tie⟩ := constraint odd hd R c u pos lower shape same
  rcases lt_or_eq_of_le le with lt|eq
  · obtain ⟨z,hz⟩ := early lt
    omega
  · obtain ⟨z,hz⟩ := tie eq
    have unit : moebius (radical d)=1 ∨ moebius (radical d)= -1 := moebius_ne_zero_iff_eq_or.mp
      (moebius_ne_zero_iff_squarefree.mpr squarefree_radical)
    rcases unit with u1|u1 <;> omega
#print axioms weight_floor

theorem residue_classes {k d s : ℕ} (odd : Odd d) (hd : 0<d) (R : Finset ℕ)
    (c u : ℕ → ℕ) (pos : 0<s) (lower : ∀p∈R,s≤c p)
    (shape : ∀p∈R,p+1=2*257^(c p)*u p)
    (same : fibre (257^(2^k)) d = ∏p∈R,p) :
    let r := 2^k*(d/radical d)
    (s<r ∧ weight R c u s % 257=0) ∨
    (s=r ∧ weight R c u s % 257=128 ∧ moebius (radical d)=1) ∨
    (s=r ∧ weight R c u s % 257=129 ∧ moebius (radical d)= -1) := by
  obtain ⟨le,early,tie⟩ := constraint odd hd R c u pos lower shape same
  rcases lt_or_eq_of_le le with lt|eq
  · obtain ⟨z,hz⟩ := early lt
    left
    refine ⟨lt,?_⟩
    have mult : weight R c u s=257*(129*z-weight R c u s) := by linarith only [hz]
    exact Int.emod_eq_zero_of_dvd ⟨_,mult⟩
  · obtain ⟨z,hz⟩ := tie eq
    have unit : moebius (radical d)=1 ∨ moebius (radical d)= -1 :=
      moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr squarefree_radical)
    rcases unit with h|h
    · refine Or.inr (Or.inl ⟨eq,?_,h⟩)
      have mult : weight R c u s = 128 + 257*(129*z-weight R c u s-1) := by linarith only [hz,h]
      conv_lhs => rw [mult,Int.add_mul_emod_self_left]
      decide
    · refine Or.inr (Or.inr ⟨eq,?_,h⟩)
      have mult : weight R c u s = 129 + 257*(129*z-weight R c u s) := by linarith only [hz,h]
      conv_lhs => rw [mult,Int.add_mul_emod_self_left]
      decide
#print axioms residue_classes

end RepeatedWeightedDigit
