import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace ScoutKept223
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

def outside (r : ℕ) : Prop := r<477 ∧ r≠3 ∧ r≠5 ∧ r≠7 ∧ r≠19 ∧ r≠31 ∧ r≠223
instance (r : ℕ) : Decidable (outside r) := by unfold outside; infer_instance

def bad (q c r : ℕ) : Prop :=
  outside q ∨ q=607 ∨ q=1783 ∨ (1<r ∧ r<q ∧ r∣q) ∨
  (r.Prime ∧ r≠2 ∧ r≠257 ∧ r∣q+1 ∧
    (r<c ∨ outside r ∨ r*r∣q+1 ∨ (r%3=2 ∧ r≠5) ∨ r=607 ∨ r=1783))
instance (q c r : ℕ) : Decidable (bad q c r) := by unfold bad; infer_instance

private theorem shift_mod_six {p : ℕ} (odd : p%2=1) (rem : p%3=1) : (p+1)%6=2 := by
  have tab : ∀ t : Fin 6, t.val%2=1 → t.val%3=1 → t.val=1 := by decide
  have a := (Nat.mod_mod_of_dvd p (by decide : 2∣6)).trans odd
  have b := (Nat.mod_mod_of_dvd p (by decide : 3∣6)).trans rem
  have g := tab ⟨p%6,Nat.mod_lt _ (by decide)⟩ a b
  change p%6=1 at g
  rw [Nat.add_mod,g]

private theorem use_table {c low n p : ℕ} {keep : List ℕ} (row : List ℕ)
    (cm : c%6=1) (top : low≤(6*n+2)*c-1)
    (table : ∀ i : Fin n, let q := (6*i.val+2)*c-1
      low≤q ∨ q∈keep ∨ bad q c (row[i.val]?.getD 0))
    (pr : p.Prime) (p2 : p≠2) (rem : p%3=1) (dv : c∣p+1)
    (valid : ∀ r, ¬bad p c r) : low≤p ∨ p∈keep := by
  obtain ⟨k,hk⟩ := dv
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two p2)
  have pm := shift_mod_six odd rem
  have km : k%6=2 := by
    rw [hk,Nat.mul_mod,cm,one_mul,Nat.mod_mod] at pm
    exact pm
  have reconstruct : 6*(k/6)+2=k := by simpa only [km] using Nat.div_add_mod k 6
  have eq : (6*(k/6)+2)*c-1=p := by rw [reconstruct,Nat.mul_comm k c,←hk] <;> omega
  by_cases hi : k/6<n
  · have cert := table ⟨k/6,hi⟩
    change low≤(6*(k/6)+2)*c-1 ∨ (6*(k/6)+2)*c-1∈keep ∨ _ at cert
    simp only [eq] at cert
    exact cert.imp_right (fun h => h.resolve_right (valid _))
  · have cmp := Nat.mul_le_mul_right c (show 6*n+2≤6*(k/6)+2 by omega)
    omega

private def row19 : List ℕ := [0, 0, 0, 0, 17, 0, 7, 5, 13, 7, 11, 17, 5, 7, 23, 23, 7, 5, 5, 29, 7, 11, 5, 5, 47, 19, 79, 5, 5, 11, 7, 47, 5, 29, 7, 53, 41, 5, 17, 59, 11, 7, 5, 11, 31, 17, 139, 5, 7, 37, 151, 7, 5, 5, 11, 7, 13, 5, 61, 89, 13, 23, 5, 5, 193, 11, 199, 5, 5, 7, 211, 47, 5, 13, 37, 31, 7, 5, 5, 7, 241, 73, 5, 7, 11, 71, 13, 5, 5, 17, 7, 29, 5, 5, 283, 11, 79, 5, 11, 13, 7, 19, 5, 5, 7, 79, 17, 5, 53, 11, 331, 7, 5, 5, 7, 173, 89, 5, 7, 61, 11, 7, 5, 17, 373, 7, 379, 5, 5, 23, 83, 11, 5, 5, 13, 7, 409, 5, 13, 7, 17, 53, 5, 5, 433, 109, 7, 5, 37, 29, 11, 13, 5, 7, 73, 233, 71, 5, 5, 41, 7, 53, 5, 43, 11, 47, 67, 5, 31, 97, 7, 0]
theorem floor19 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 19∣p+1) (valid : ∀ r, ¬bad p 19 r) : 19531≤p ∨ p∈([] : List ℕ) := by
  apply use_table (n:=172) row19 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor19

private def row223 : List ℕ := [0, 0, 7, 7, 11, 5, 37, 11, 5, 7, 5, 59, 29, 5, 127, 5, 13, 7, 19, 29, 5, 17, 67, 5, 7, 5, 11, 41, 167, 13, 5, 7, 97, 103, 71, 5, 173, 11, 7, 59, 5, 29, 13, 37, 23, 5, 47, 71, 11, 149, 5, 7, 7, 5, 139, 5, 19, 41, 5, 7, 5, 137, 11, 101, 193, 5, 7, 0]
theorem floor223 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 223∣p+1) (valid : ∀ r, ¬bad p 223 r) : 90000≤p ∨ p∈([] : List ℕ) := by
  apply use_table (n:=68) row223 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor223

private def row991 : List ℕ := [7, 0, 7, 5, 5, 19, 19, 7, 5, 5, 31, 79, 13, 5, 5, 0]
theorem floor991 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 991∣p+1) (valid : ∀ r, ¬bad p 991 r) : 90000≤p ∨ p∈([7927] : List ℕ) := by
  apply use_table (n:=16) row991 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor991

private def row7927 : List ℕ := [83, 5]
theorem floor7927 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 7927∣p+1) (valid : ∀ r, ¬bad p 7927 r) : 90000≤p ∨ p∈([] : List ℕ) := by
  apply use_table (n:=2) row7927 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor7927

private def row4111 : List ℕ := [0, 0, 67, 5]
theorem floor4111 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 4111∣p+1) (valid : ∀ r, ¬bad p 4111 r) : 90000≤p ∨ p∈([8221, 32887] : List ℕ) := by
  apply use_table (n:=4) row4111 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor4111

private def row8221 : List ℕ := [41, 13]
theorem floor8221 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 8221∣p+1) (valid : ∀ r, ¬bad p 8221 r) : 90000≤p ∨ p∈([] : List ℕ) := by
  apply use_table (n:=2) row8221 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor8221

private def row8191 : List ℕ := [0, 7]
theorem floor8191 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 8191∣p+1) (valid : ∀ r, ¬bad p 8191 r) : 90000≤p ∨ p∈([16381] : List ℕ) := by
  apply use_table (n:=2) row8191 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor8191

private def row16381 : List ℕ := [181]
theorem floor16381 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 16381∣p+1) (valid : ∀ r, ¬bad p 16381 r) : 90000≤p ∨ p∈([] : List ℕ) := by
  apply use_table (n:=1) row16381 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor16381

private def row16447 : List ℕ := [7]
theorem floor16447 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 16447∣p+1) (valid : ∀ r, ¬bad p 16447 r) : 90000≤p ∨ p∈([] : List ℕ) := by
  apply use_table (n:=1) row16447 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor16447

private def row31 : List ℕ := [0, 0, 0, 5, 5, 0, 11, 29, 5, 5, 17, 7, 37, 37, 5, 23, 7, 11, 7, 5, 19, 0]
theorem floor31 {p : ℕ} (pr : p.Prime) (p2 : p≠2) (rem : p%3=1)
    (dv : 31∣p+1) (valid : ∀ r, ¬bad p 31 r) : 3967≤p ∨ p∈([991] : List ℕ) := by
  apply use_table (n:=22) row31 (by decide) (by decide) _ pr p2 rem dv valid
  decide +kernel
#print axioms floor31
end ScoutKept223
