import LargestChildForest

/-! A missing endpoint forces a genuine branch when tracing odd parts
of shifts, even when the rest of the forest has unrestricted width. -/
namespace PrimeIndexFirstBranch
open Finset LargestChildForest

theorem pair_at_exit {P : Finset ℕ} {F e p x b : ℕ} (G : Forest P F e)
    (hp : p∈P) (hx : x∉P) (big : 1<x) (oddx : Odd x)
    (edge : p+1=2^b*x) (free : ¬257∣p+1) :
    ∃r∈P,∃s∈P,r∣p+1 ∧ s∣p+1 ∧ r<s := by
  let S := children P p
  have z := Nat.factorization_eq_zero_of_not_dvd free
  have prod := G.shift_product p hp
  rw [z,pow_zero,mul_one] at prod
  change p+1=2^(p+1).factorization 2*(∏q∈S,q) at prod
  have dx : x∣∏q∈S,q := by
    apply (oddx.coprime_two_right.pow_right _).dvd_of_dvd_mul_left
    rw [←prod,edge]
    exact dvd_mul_left .. 
  have nonempty : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,prod_empty] at dx
    have := Nat.le_of_dvd (by decide) dx
    omega
  let s := pick S
  have hs : s∈S := pick_mem nonempty
  obtain ⟨sp,sd⟩ := mem_filter.mp hs
  have side : (sides S).Nonempty := by
    by_contra h
    rw [split,not_nonempty_iff_eq_empty.mp h,prod_empty,one_mul] at dx
    have same := ((Nat.dvd_prime (G.ordinary s sp).1).mp dx).resolve_left (by omega)
    exact hx (same ▸ sp)
  obtain ⟨r,hr⟩ := side
  obtain ⟨neq,mem⟩ := mem_erase.mp hr
  obtain ⟨rp,rd⟩ := mem_filter.mp mem
  exact ⟨r,rp,s,sp,rd,sd,(le_pick mem).lt_of_ne neq⟩

theorem first_branch {P : Finset ℕ} {F e h : ℕ} (G : Forest P F e)
    (x b : ℕ→ℕ) (head : x 0∈P) (last : x h∉P)
    (big : ∀j<h,1<x (j+1)) (odd : ∀j<h,Odd (x (j+1)))
    (edges : ∀j<h,x j+1=2^(b j)*x (j+1))
    (free : ∀j<h,¬257∣x j+1) :
    ∃j<h,(∀i≤j,x i∈P) ∧ ∃r∈P,∃s∈P,r∣x j+1 ∧ s∣x j+1 ∧ r<s := by
  classical
  let fail : ∃i, x i∉P := ⟨h,last⟩
  let n := Nat.find fail
  have hn : x n∉P := Nat.find_spec fail
  have hnle : n≤h := Nat.find_min' fail last
  have hnpos : 0<n := by
    by_contra! zero
    have eq : n=0 := by omega
    exact hn (eq ▸ head)
  let j := n-1
  have eq : j+1=n := by dsimp [j]; omega
  have less : j<h := by omega
  have visited (i) (hi : i≤j) : x i∈P := by
    by_contra no
    have bound : n ≤ i := Nat.find_min' fail no
    omega
  refine ⟨j,less,visited,?_⟩
  exact pair_at_exit G (visited j le_rfl) (eq ▸ hn) (big j less) (odd j less) (edges j less) (free j less)

#print axioms first_branch
end PrimeIndexFirstBranch
