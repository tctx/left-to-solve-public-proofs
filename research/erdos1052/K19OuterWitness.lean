import KnownParentCut

/-! Physical semantics of a branch certificate using a required set and a possible set. -/
namespace K19OuterWitness
open Finset JointClosedCut OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def massOf (S : Finset ℕ) : ℚ := ∏p∈S,mass p
def upper (h : ℕ) (cap : ℚ) (K Q : Finset ℕ) : ℚ :=
  massOf Q*(B h)^(Q.filter (fun p=>∀q∈K,¬p∣q+1)).card*cap

structure Context (X : Finset ℕ) (h : ℕ) (cap lo hi : ℚ) : Prop where
  high : ∀ K, K⊆X → massOf K < hi
  low : ∀ K Q, K⊆X → X⊆Q → lo < upper h cap K Q
  unique : ∀ q∈X,∀p∈X,∀v∈X,q∣p+1 → q∣v+1 → p=v

theorem from_balance {h a e : ℕ} {cap lo hi : ℚ} {P F : Finset ℕ} (hh : 2 ≤ h)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,h<x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,B x)≤cap)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : F⊆P) (closed : ∀p∈F,∀q∈P,q∣p+1 → q∈F)
    (window : lo < massOf F ∧ massOf F < hi) :
    Context (F.filter (·≤h)) h cap lo hi := by
  have hpr : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩
  have hk : ∀w:ℕ,w.Prime → w∣257^e → w∈({257}:Finset ℕ) :=
    fun w hw hd=>mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hw (by norm_num)).mp (hw.dvd_of_dvd_pow hd))
  obtain ⟨_,_,uniq,_⟩ := facts hpr hk bal
  constructor
  · intro K k
    apply lt_of_le_of_lt _ window.2
    exact prod_le_prod_of_subset_of_one_le (k.trans (filter_subset _ _))
      (fun _ _ => by unfold mass; positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  · intro K Q k q
    exact window.1.trans_le (known_parent_cut hh smooth hpr bal sub closed k q)
  · intro q hq p hp v hv dp dv
    have qp := sub (mem_filter.mp hq).1
    exact uniq q (pr q qp).1 (pr q qp).2.1 (by simpa using (pr q qp).2.2)
      p (sub (mem_filter.mp hp).1) v (sub (mem_filter.mp hv).1) dp dv

def Reject (X K Q : Finset ℕ) : Prop := K⊆X → X⊆Q → False

theorem split {X K Q : Finset ℕ} (p : ℕ) (left : Reject X K (Q.erase p))
    (right : Reject X (insert p K) Q) : Reject X K Q := by
  intro k q
  by_cases hp : p∈X
  · exact right (insert_subset hp k) q
  · exact left k (fun x hx=>mem_erase.mpr ⟨fun eq=>hp (eq ▸ hx),q hx⟩)

theorem high {X h cap lo hi K Q} (ctx : Context X h cap lo hi) (v : hi ≤ massOf K) : Reject X K Q :=
  fun k _ => (ctx.high K k).not_ge v
theorem low {X h cap lo hi K Q} (ctx : Context X h cap lo hi) (v : upper h cap K Q≤lo) : Reject X K Q :=
  fun k q => (ctx.low K Q k q).not_ge v
theorem clash {X h cap lo hi K Q} (ctx : Context X h cap lo hi) (q p v : ℕ)
    (mem : q∈K ∧ p∈K ∧ v∈K) (divs : q∣p+1 ∧ q∣v+1 ∧ p≠v) : Reject X K Q :=
  fun k _ => divs.2.2 (ctx.unique q (k mem.1) p (k mem.2.1) v (k mem.2.2) divs.1 divs.2.1)

#print axioms from_balance
#print axioms split
end K19OuterWitness
