import ElevenPrimePowerResidues
import ElevenDyadicFork
import PrimeIndexFirstBranch

/-! An odd prime-power label either has two roots or has a genuine fork
within nine vertices, with no bound on total 257 charge. -/
namespace PrimePowerElevenForest
open Finset LargestChildForest

theorem forced_fork {P : Finset ℕ} {F e A : ℕ} (G : Forest P F e)
    (head : A∈P) (notOne : A%11≠1) (one : A%257=1) (largeTwo : 2048∣A-1) :
    ∃ (x : ℕ→ℕ) (j : ℕ), x 0=A ∧ j<9 ∧ (∀i≤j,x i∈P) ∧
      (∀i<j,x i+1=2*x (i+1)) ∧ ∃p∈P,∃q∈P,p∣x j+1 ∧ q∣x j+1 ∧ p<q := by
  have other : 257∣A-1 := by omega
  obtain ⟨h,heq⟩ := (by decide : Nat.Coprime 2048 257).mul_dvd_of_dvd_of_dvd largeTwo other
  have top : A=1+2048*257*h := by omega
  have nz : h%11≠0 := by omega
  have pos : 0<h := by omega
  obtain ⟨s,hs,bad⟩ := ElevenDyadicFork.composite_on_path nz
  let x (i : ℕ) := 2^(11-i)*257*h+1
  let stop := 9-s
  have hstop : stop≤9 := by dsimp [stop]; omega
  have endpow : 11-stop=s+2 := by dsimp [stop]; omega
  have last : x stop∉P := by
    intro hp
    have pr := (G.ordinary _ hp).1
    apply bad
    simpa only [x,endpow] using pr
  have root : x 0=A := by simp [x,top,Nat.add_comm]
  have edge (i : ℕ) (hi : i<stop) : x i+1=2*x (i+1) := by
    have hi' : i≤8 := by omega
    interval_cases i <;> simp [x] <;> omega
  have odd (i : ℕ) (hi : i<stop) : Odd (x (i+1)) := by
    have hi' : i≤8 := by omega
    refine ⟨2^(9-i)*257*h,?_⟩
    interval_cases i <;> simp [x] <;> omega
  have big (i : ℕ) (hi : i<stop) : 1<x (i+1) := by
    have hmul : 0 < 2^(11-(i+1))*257*h := by positivity
    dsimp [x]
    omega
  have free (i : ℕ) (_ : i<stop) : ¬257∣x i+1 := by
    intro hd
    have dd : 257 ∣ 2^(11-i)*257*h := dvd_mul_of_dvd_left (dvd_mul_left 257 _) _
    change 257∣2^(11-i)*257*h+1+1 at hd
    omega
  obtain ⟨j,less,vis,fork⟩ := PrimeIndexFirstBranch.first_branch G x (fun _=>1)
    (root ▸ head) last big odd (by simpa using edge) free
  exact ⟨x,j,root,by omega,vis,fun i hi=>edge i (hi.trans less),fork⟩

#print axioms forced_fork
end PrimePowerElevenForest
