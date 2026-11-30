import PrimeRay1783Cut
namespace PrimeRayDepthThree
open PrimeRay1783Cut (NoFactor)
def Tested (allowed : List Nat) (a n w : Nat) : Prop :=
  let y := 2^n*a-1
  y∈allowed ∨ (1<w ∧ w<y ∧ y%w=0)
instance (allowed : List Nat) (a n w : Nat) : Decidable (Tested allowed a n w) := by unfold Tested; infer_instance

theorem within (allowed : List Nat) {escape a p k K : Nat} (w : List Nat) (step : p+1=2^k*a) (small : p<escape)
    (hi : escape<2^K*a) (tab : ∀j : Fin K, Tested allowed a j.val (w[j.val]?.getD 0)) (pr : NoFactor p) : p∈allowed := by
  have hk : k<K := by
    by_cases h : k<K
    · exact h
    · exfalso
      have bound := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h))
      omega
  have pass := tab ⟨k,hk⟩
  change 2^k*a-1 ∈ allowed ∨ _ at pass
  have eq : 2^k*a-1=p := by omega
  simp only [eq] at pass
  rcases pass with h|⟨lo,lt,dv⟩
  · exact h
  · exact False.elim (pr _ lo lt dv)


def escape : Nat := 325730739022059682669453628037812992186498829778943
def level1 : List Nat := [228223]
private def w1783 : List Nat := [2, 5, 3, 17, 3, 5, 3, 0, 3, 5, 3, 13, 3, 5, 3, 29, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 31, 3, 5, 3, 13, 3, 5, 3, 227, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 58403, 3, 5, 3, 13, 3, 5, 3, 55337, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 67, 3, 5, 3, 13, 3, 5, 3, 239, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 1091, 3, 5, 3, 13, 3, 5, 3, 23, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 29, 3, 5, 3, 13, 3, 5, 3, 137, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 31, 3, 5, 3, 13, 3]
private theorem step1783 {p k : Nat} (eq : p+1=2^k*1783) (small : p<escape) (pr : NoFactor p) : p∈level1 :=
  within level1 (K:=157) w1783 eq small (by decide) (by decide +kernel) pr
def level2 : List Nat := [29212543, 137952338664954757069483802623, 35315798698228417809787853471743]
private def w228223 : List Nat := [2, 5, 3, 17, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 31, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5, 3, 271, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 11, 3, 5, 3, 31, 3, 5, 3, 7, 3, 5, 3, 283, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 0, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 127, 3, 5, 3, 7, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 43, 3, 5, 3, 7, 3, 5, 3, 31, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5]
private theorem step228223 {p k : Nat} (eq : p+1=2^k*228223) (small : p<escape) (pr : NoFactor p) : p∈level2 :=
  within level2 (K:=150) w228223 eq small (by decide) (by decide +kernel) pr
def level3 : List Nat := []
private def w29212543 : List Nat := [2, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 23, 3, 5, 3, 17, 3, 5, 3, 6991, 3, 5, 3, 11, 3, 5, 3, 1543, 3, 5, 3, 17, 3, 5, 3, 41, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 29, 3, 5, 3, 17, 3, 5, 3, 199, 3, 5, 3, 11, 3, 5, 3, 12440479, 3, 5, 3, 17, 3, 5, 3, 41, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 421, 3, 5, 3, 17, 3, 5, 3, 23, 3, 5, 3, 11, 3, 5, 3, 29, 3, 5, 3, 17, 3, 5, 3, 41, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 28885979, 3, 5, 3, 17, 3, 5, 3]
private theorem step29212543 {p k : Nat} (eq : p+1=2^k*29212543) (small : p<escape) (pr : NoFactor p) : p∈level3 :=
  within level3 (K:=143) w29212543 eq small (by decide) (by decide +kernel) pr
private def w137952338664954757069483802623 : List Nat := [2, 5, 3, 17, 3, 5, 3, 97, 3, 5, 3, 17, 3, 5, 3, 149836613, 3, 5, 3, 11, 3, 5, 3, 101, 3, 5, 3, 17, 3, 5, 3, 569, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 1613, 3, 5, 3, 17, 3, 5, 3, 97, 3, 5, 3, 11, 3, 5, 3, 79, 3, 5, 3, 17, 3, 5, 3]
private theorem step137952338664954757069483802623 {p k : Nat} (eq : p+1=2^k*137952338664954757069483802623) (small : p<escape) (pr : NoFactor p) : p∈level3 :=
  within level3 (K:=71) w137952338664954757069483802623 eq small (by decide) (by decide +kernel) pr
private def w35315798698228417809787853471743 : List Nat := [2, 5, 3, 7, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 836047, 3, 5, 3, 7, 3, 5, 3, 47, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5, 3, 196303, 3, 5, 3, 17, 3, 5, 3]
private theorem step35315798698228417809787853471743 {p k : Nat} (eq : p+1=2^k*35315798698228417809787853471743) (small : p<escape) (pr : NoFactor p) : p∈level3 :=
  within level3 (K:=63) w35315798698228417809787853471743 eq small (by decide) (by decide +kernel) pr
theorem escape_in_three {a b c i j k : Nat} (pa : NoFactor a) (pb : NoFactor b) (pc : NoFactor c)
    (ab : a≤b) (bc : b≤c)
    (x : a+1=2^i*1783) (y : b+1=2^j*a) (z : c+1=2^k*b) : escape≤c := by
  by_cases h : c<escape
  · have aa := step1783 x (Nat.lt_of_le_of_lt (Nat.le_trans ab bc) h) pa
    simp only [level1,List.mem_cons,List.not_mem_nil,or_false] at aa
    subst a
    have bb := step228223 y (Nat.lt_of_le_of_lt bc h) pb
    simp only [level2,List.mem_cons,List.not_mem_nil,or_false] at bb
    rcases bb with rfl|rfl|rfl
    · exact False.elim (List.not_mem_nil (step29212543 z h pc))
    · exact False.elim (List.not_mem_nil (step137952338664954757069483802623 z h pc))
    · exact False.elim (List.not_mem_nil (step35315798698228417809787853471743 z h pc))
  · omega
#print axioms escape_in_three
end PrimeRayDepthThree
