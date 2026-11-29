import JointListKernel
import JointArcTable

/-! Certification of individual ancestor and incompatible-parent bits over indexed prime labels. -/
namespace JointListedMask
open JointListKernel JointSearch

def Rows (ok : ℕ → ℕ → Bool) : MaskMap → Bool
  | .nil => true
  | .node l k m r => Rows ok l && ok k m && Rows ok r

theorem row_get {ok : ℕ → ℕ → Bool} {M : MaskMap} (good : Rows ok M=true)
    {v i : ℕ} (hit : (M.get v).testBit i=true) : ok v (M.get v)=true := by
  induction M with
  | nil => simp [MaskMap.get] at hit
  | node l k m r il ir =>
    simp only [Rows,Bool.and_eq_true] at good
    simp only [MaskMap.get] at hit ⊢
    by_cases lt : v<k
    · simp only [if_pos lt] at hit ⊢
      exact il good.1.1 hit
    · simp only [if_neg lt] at hit ⊢
      by_cases eq : v=k
      · subst v
        simpa using good.1.2
      · simp only [if_neg eq] at hit ⊢
        exact ir good.2 hit

def via (kids : ℕ→List ℕ) (idx : MaskMap) (m p : ℕ) :=
  (kids p).any fun c => decide (c<p) && m.testBit (idx.get c)

def aboveRow (pool : List Label) (kids : ℕ→List ℕ) (idx : MaskMap) (v m : ℕ) :=
  if m=0 then true else pool.all fun p => !(m.testBit p.index) ||
    (p.value==v || via kids idx m p.value)

def clashRow (pool : List Label) (kids : ℕ→List ℕ) (idx : MaskMap) (v m : ℕ) :=
  if m=0 then true else pool.all fun p => !(m.testBit p.index) ||
    ((p.value != v && (kids p.value).any (fun c => (kids v).contains c)) || via kids idx m p.value)

def indexed (pool : List Label) (idx : MaskMap) := pool.all fun p => idx.get p.value == p.index

private theorem step {kids idx m p} (h : via kids idx m p=true) :
    ∃c∈kids p,c<p ∧ m.testBit (idx.get c)=true := by
  obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp h
  exact ⟨c,hc,by simpa only [Bool.and_eq_true,decide_eq_true_eq] using hit⟩

theorem above {pool : List Label} {kids : ℕ→List ℕ} {idx mask : MaskMap}
    (ix : indexed pool idx=true) (ok : Rows (aboveRow pool kids idx) mask=true) {X : Finset ℕ}
    (listed : ∀p∈X,p∈pool.map Label.value) (closed : ∀p∈X,∀c∈kids p,c∈X)
    {v : ℕ} {p : Label} (pm : p∈pool) (hp : p.value∈X) (hit : (mask.get v).testBit p.index=true) : v∈X := by
  generalize hn : p.value = n at hp
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have row := row_get ok hit
    have nz : mask.get v ≠ 0 := by intro z; simp [z] at hit
    rw [aboveRow,if_neg nz] at row
    have rule := List.all_eq_true.mp row p pm
    simp only [hit,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at rule
    rcases rule with eq|link
    · simpa only [← eq,hn] using hp
    · obtain ⟨c,hc,lt,bit⟩ := step link
      have cx := closed n hp c (hn ▸ hc)
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp (listed c cx)
      have idq := beq_iff_eq.mp (List.all_eq_true.mp ix q hq)
      rw [←eq,idq] at bit
      exact ih c (hn ▸ lt) hq bit eq cx

theorem clash {pool : List Label} {kids : ℕ→List ℕ} {idx mask : MaskMap}
    (ix : indexed pool idx=true) (ok : Rows (clashRow pool kids idx) mask=true) {X Y : Finset ℕ}
    (listed : ∀p∈Y,p∈pool.map Label.value) (closed : ∀p∈Y,∀c∈kids p,c∈Y)
    (unique : ∀a∈X,∀b∈Y,∀c∈kids a,c∈kids b → a=b)
    {v : ℕ} {p : Label} (pm : p∈pool) (hv : v∈X) (hp : p.value∈Y)
    (hit : (mask.get v).testBit p.index=true) : False := by
  generalize hn : p.value = n at hp
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have row := row_get ok hit
    have nz : mask.get v ≠ 0 := by intro z; simp [z] at hit
    rw [clashRow,if_neg nz] at row
    have rule := List.all_eq_true.mp row p pm
    simp only [hit,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne] at rule
    rcases rule with ⟨ne,common⟩|link
    · obtain ⟨c,hc,cv⟩ := List.any_eq_true.mp common
      exact ne (unique v hv p.value (hn ▸ hp) c (List.contains_iff_mem.mp cv) hc).symm
    · obtain ⟨c,hc,lt,bit⟩ := step link
      have cy := closed n hp c (hn ▸ hc)
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp (listed c cy)
      have idq := beq_iff_eq.mp (List.all_eq_true.mp ix q hq)
      rw [←eq,idq] at bit
      exact ih c (hn ▸ lt) hq bit eq cy

#print axioms above
#print axioms clash
end JointListedMask
