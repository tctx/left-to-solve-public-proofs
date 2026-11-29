import MixedCyclotomicPhase

/-! A rectangle of two moving prime-power exponents has discrepancy at
most one from the three-quarter density, independently of both lengths. -/
namespace MixedCyclotomicPhase.Rectangle
open MixedCyclotomicPhase MixedCyclotomicTower

def hit (a c : Fin 5) := if a=c then 0 else 1

def row (r c : Fin 5) : Nat→Fin 5→Nat
  | 0,_ => 0
  | m+1,a => hit a c + row r c m (a*r)

def rect (q r c : Fin 5) : Nat→Nat→Fin 5→Nat
  | 0,_,_ => 0
  | n+1,m,a => row r c m a + rect q r c n m (a*q)

private theorem cycle : ∀a q : Fin 5,allowed q→a*q*q*q*q=a := by decide +kernel
private theorem nz : ∀a q : Fin 5,a≠0→allowed q→a*q≠0 := by decide +kernel
private theorem rotate : ∀a q r : Fin 5,(a*q)*r=(a*r)*q := by decide +kernel
private theorem fourHits : ∀a q c : Fin 5,a≠0→allowed q→c≠0→
    hit a c + hit (a*q) c + hit (a*q*q) c + hit (a*q*q*q) c=3 := by decide +kernel

private theorem row_four (a r c : Fin 5) (ha : a≠0) (hr : allowed r) (hc : c≠0) (m : Nat) :
    row r c (m+4) a=row r c m a+3 := by
  simp only [row,cycle a r hr]
  have b := fourHits a r c ha hr hc
  omega

private theorem orbit (q r c : Fin 5) (hq : allowed q) (hr : allowed r) (hc : c≠0)
    (m : Nat) (a : Fin 5) (ha : a≠0) :
    row r c m a + row r c m (a*q) + row r c m (a*q*q) + row r c m (a*q*q*q)=3*m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    have old := ih (a*r) (nz _ _ ha hr)
    have now := fourHits a q c ha hq hc
    simp only [row,Nat.mul_succ]
    rw [rotate a q r,rotate (a*q) q r,rotate a q r,rotate (a*q*q) q r,rotate (a*q) q r,rotate a q r]
    omega

private theorem rows_four (a q r c : Fin 5) (ha : a≠0) (hq : allowed q) (hr : allowed r) (hc : c≠0) (n m : Nat) :
    rect q r c (n+4) m a=rect q r c n m a+3*m := by
  simp only [rect,cycle a q hq]
  have e := orbit q r c hq hr hc m a ha
  omega

private theorem cols_four (a q r c : Fin 5) (ha : a≠0) (hq : allowed q) (hr : allowed r) (hc : c≠0) (n m : Nat) :
    rect q r c n (m+4) a=rect q r c n m a+3*n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [rect,Nat.mul_succ,row_four a r c ha hr hc,ih _ (nz _ _ ha hq)]
    omega

def Near (n m v : Nat) := 3*(n*m)≤4*v+4 ∧ 4*v≤3*(n*m)+4

private theorem small : ∀a q r c : Fin 5,a≠0→allowed q→allowed r→c≠0→∀n m : Fin 4,
    Near n.val m.val (rect q r c n.val m.val a) := by unfold Near; decide +kernel

theorem density (a q r c : Fin 5) (ha : a≠0) (hq : allowed q) (hr : allowed r) (hc : c≠0) (n m : Nat) :
    Near n m (rect q r c n m a) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases big : 4≤n
    · obtain ⟨u,rfl⟩ : ∃u,n=u+4 := ⟨n-4,by omega⟩
      have h := ih u (by omega)
      rw [rows_four a q r c ha hq hr hc]
      simp only [Near,Nat.add_mul,Nat.mul_add] at h ⊢
      omega
    · clear ih
      induction m using Nat.strongRecOn with
      | ind m jm =>
        by_cases tall : 4≤m
        · obtain ⟨v,rfl⟩ : ∃v,m=v+4 := ⟨m-4,by omega⟩
          have h := jm v (by omega)
          rw [cols_four a q r c ha hq hr hc]
          simp only [Near,Nat.mul_add] at h ⊢
          omega
        · exact small a q r c ha hq hr hc ⟨n,by omega⟩ ⟨m,by omega⟩

#print axioms density
end MixedCyclotomicPhase.Rectangle
