import Std
namespace PrimeRay1783Cut
def escape : Nat := 137952338664954757069483802623
def core : List Nat := [1783,228223,29212543]
def Tested (a n w : Nat) : Prop :=
  let y := 2^n*a-1
  y∈core ∨ (1<w ∧ w<y ∧ y%w=0)
instance (a n w : Nat) : Decidable (Tested a n w) := by unfold Tested; infer_instance

def NoFactor (p : Nat) := ∀q,1<q → q<p → p%q≠0

theorem within {a p k K : Nat} (w : List Nat) (step : p+1=2^k*a) (small : p<escape)
    (hi : escape<2^K*a) (tab : ∀j : Fin K, Tested a j.val (w[j.val]?.getD 0)) (pr : NoFactor p) : p∈core := by
  have hk : k<K := by
    by_cases h : k<K
    · exact h
    · exfalso
      have bound := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt h))
      omega
  have pass := tab ⟨k,hk⟩
  change 2^k*a-1 ∈ core ∨ _ at pass
  have eq : 2^k*a-1=p := by omega
  simp only [eq] at pass
  rcases pass with h|⟨lo,lt,dv⟩
  · exact h
  · exact False.elim (pr _ lo lt dv)

private def w1783 : List Nat := [2, 5, 3, 17, 3, 5, 3, 0, 3, 5, 3, 13, 3, 5, 3, 29, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 31, 3, 5, 3, 13, 3, 5, 3, 227, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 58403, 3, 5, 3, 13, 3, 5, 3, 55337, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 67, 3, 5, 3, 13, 3, 5]
private theorem step1783 {p k : Nat} (h : p+1=2^k*1783) (small : p<escape) (pr : NoFactor p) : p∈core :=
  within (K:=86) w1783 h small (by decide) (by decide +kernel) pr
private def w228223 : List Nat := [2, 5, 3, 17, 3, 5, 3, 0, 3, 5, 3, 7, 3, 5, 3, 31, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 7, 3, 5, 3, 271, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 11, 3, 5, 3, 31, 3, 5, 3, 7, 3, 5, 3, 283, 3, 5, 3, 17, 3, 5, 3, 7, 3, 5, 3, 17, 3, 5, 3]
private theorem step228223 {p k : Nat} (h : p+1=2^k*228223) (small : p<escape) (pr : NoFactor p) : p∈core :=
  within (K:=79) w228223 h small (by decide) (by decide +kernel) pr
private def w29212543 : List Nat := [2, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 23, 3, 5, 3, 17, 3, 5, 3, 6991, 3, 5, 3, 11, 3, 5, 3, 1543, 3, 5, 3, 17, 3, 5, 3, 41, 3, 5, 3, 17, 3, 5, 3, 11, 3, 5, 3, 17, 3, 5, 3, 29, 3, 5, 3, 17, 3, 5, 3, 199, 3, 5, 3, 11, 3, 5, 3, 12440479, 3]
private theorem step29212543 {p k : Nat} (h : p+1=2^k*29212543) (small : p<escape) (pr : NoFactor p) : p∈core :=
  within (K:=73) w29212543 h small (by decide) (by decide +kernel) pr
theorem closed {a p k : Nat} (ha : a∈core) (step : p+1=2^k*a) (small : p<escape) (pr : NoFactor p) : p∈core := by
  simp only [core,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact step1783 step small pr
  · exact step228223 step small pr
  · exact step29212543 step small pr
#print axioms closed
end PrimeRay1783Cut
