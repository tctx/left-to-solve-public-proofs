import ForestReciprocalEstimates
import Mathlib.Algebra.BigOperators.Field
import FinitePremergeWeights
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open FibreByteTable
open scoped Classical
namespace CanonicalPremerge

/-- A leaf has no ordinary prime child. -/
def leaf (T : Finset ℕ) (q : ℕ) := q∈T ∧ ∀d∈T, ¬d∣q+1

/-- Ascend only when q is the *only* ordinary prime child of p. -/
def unary (T : Finset ℕ) (q p : ℕ) :=
  q∈T ∧ p∈T ∧ q∣p+1 ∧ ∀d∈T,d∣p+1 → d=q

/-- The local, unmarked ordinary-prime support and its actual shift-ownership facts.
The size and residue assumptions are those supplied by the small fibre Euler mass. -/
structure Data (T : Finset ℕ) (v : ℕ) : Prop where
  label : ∀q∈T, q.Prime ∧ 15015<q ∧ 256^v<q ∧ q%3=1
  closed : ∀p∈T, ∀r, r.Prime → r≠2 → r∣p+1 → r∈T
  simple : ∀q∈T, ∀p∈T, ¬q*q∣p+1
  owner : ∀q∈T, ∀p∈T, ∀z∈T, q∣p+1 → q∣z+1 → p=z

private theorem exponent_odd {q p b : ℕ} (rq : q%3=1) (rp : p%3=1)
    (eq : p+1=2^b*q) : b%2=1 := by
  by_contra! deny
  have bz : b%2=0 := by omega
  have be : b=2*(b/2) := by omega
  have units : (2:ℕ)^b ≡ 1 [MOD 3] := by
    rw [be,pow_mul]
    have hh : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    simpa only [one_pow] using hh.pow (b/2)
  change 2^b%3=1%3 at units
  have ee := congrArg (fun n : ℕ=>n%3) eq
  change (p+1)%3=(2^b*q)%3 at ee
  rw [Nat.add_mod,Nat.mul_mod,units,rq,rp] at ee
  norm_num at ee

private theorem child_mem {T : Finset ℕ} {v p b u r : ℕ} (F : Data T v) (hp : p∈T)
    (odd : Odd u) (eq : p+1=2^b*u) (pr : r.Prime) (dv : r∣u) : r∈T := by
  have r2 : r≠2 := fun h => Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr (h ▸ dv))
  exact F.closed p hp r pr r2 (eq ▸ dvd_mul_of_dvd_right dv _)

theorem unary_form {T v q p} (F : Data T v) (h : unary T q p) :
    ∃b : ℕ, b%2=1 ∧ p+1=2^b*q := by
  obtain ⟨hq,hp,dq,only⟩ := h
  obtain ⟨b,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p+1=2^b*u at eq
  have pq := (F.label q hq).1
  have not2 : q≠2 := by have := (F.label q hq).2.1; omega
  have du : q∣u := (pq.dvd_mul.mp (eq ▸ dq)).resolve_left fun bad =>
    not2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow bad))
  obtain ⟨c,hc⟩ := du
  have one : c=1 := by
    by_contra no
    obtain ⟨r,pr,rc⟩ := Nat.exists_prime_and_dvd no
    have ru : r∣u := hc ▸ dvd_mul_of_dvd_right rc _
    have rd : r∣p+1 := eq ▸ dvd_mul_of_dvd_right ru _
    have e := only r (child_mem F hp odd eq pr ru) rd
    subst r
    have sq : q*q∣u := hc ▸ Nat.mul_dvd_mul_left q rc
    exact F.simple q hq p hp (eq ▸ dvd_mul_of_dvd_right sq _)
  have ue : u=q := by simpa [one] using hc
  rw [ue] at eq
  exact ⟨b,exponent_odd (F.label q hq).2.2.2 (F.label p hp).2.2.2 eq,eq⟩

theorem leaf_form {T v q} (F : Data T v) (h : leaf T q) :
    ∃s : ℕ, s%2=1 ∧ q+1=2^s*256^v := by
  obtain ⟨member,none⟩ := h
  obtain ⟨b,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  change q+1=2^b*u at eq
  have one : u=1 := by
    by_contra no
    obtain ⟨r,pr,ru⟩ := Nat.exists_prime_and_dvd no
    exact none r (child_mem F member odd eq pr ru) (eq ▸ dvd_mul_of_dvd_right ru _)
  rw [one] at eq
  have bo := exponent_odd (by decide : 1%3=1) (F.label q member).2.2.2 eq
  simp only [mul_one] at eq
  have base : 256^v=2^(8*v) := by rw [pow_mul]; rfl
  have size := (F.label q member).2.2.1
  have low : 8*v≤b := by
    by_contra! bad
    have pw := Nat.pow_le_pow_right (by decide : 0<2) bad.le
    rw [←base,←eq] at pw
    omega
  refine ⟨b-8*v,by omega,?_⟩
  rw [base,←pow_add,show b-8*v+8*v=b by omega,eq]

noncomputable def width (q p : ℕ) : ℕ := by
  classical
  exact if h : ∃b : ℕ,b%2=1 ∧ p+1=2^b*q then h.choose else 0

private theorem width_spec {T v q p} (F : Data T v) (h : unary T q p) :
    (width q p)%2=1 ∧ p+1=2^(width q p)*q := by
  unfold width
  rw [dif_pos (unary_form F h)]
  exact (unary_form F h).choose_spec

private theorem grows {T v q p} (F : Data T v) (h : unary T q p) : q<p := by
  obtain ⟨b,bo,eq⟩ := unary_form F h
  have pb : 2≤2^b := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b by omega)
  have size := (F.label q h.1).2.1
  have le := Nat.mul_le_mul_right q pb
  omega

noncomputable def up (T : Finset ℕ) (q : ℕ) : ℕ := by
  classical
  exact if h : ∃p, unary T q p then h.choose else q

private theorem up_spec {T q} (h : ∃p, unary T q p) : unary T q (up T q) := by
  unfold up; rw [dif_pos h]; exact h.choose_spec

private theorem up_eq {T v q p} (F : Data T v) (h : unary T q p) : up T q=p := by
  have u := up_spec ⟨p,h⟩
  exact F.owner q h.1 _ u.2.1 _ h.2.1 u.2.2.1 h.2.2.1

/-- All actual prime labels in the upward path specified by a list of local exponents. -/
def labels (q : ℕ) : List ℕ → List ℕ
  | [] => [q]
  | b::bs => q :: labels (2^b*q-1) bs

/-- Stop before entering the first parent with two children. fuel only bounds search. -/
noncomputable def trail (T : Finset ℕ) (q : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if ∃p, unary T q p then width q (up T q) :: trail T (up T q) n else []

private theorem descend_eq {T v q} (F : Data T v) (h : ∃p,unary T q p) :
    2^(width q (up T q))*q-1=up T q := by
  have := (width_spec F (up_spec h)).2
  omega

theorem trail_integer {T v} (F : Data T v) (n q : ℕ) (hq : q∈T) :
    integerPath q (trail T q n) := by
  have node (w : ℕ) (hw : w∈T) : w.Prime ∧ 15015<w ∧ w%3=1 :=
    ⟨(F.label w hw).1,(F.label w hw).2.1,(F.label w hw).2.2.2⟩
  induction n generalizing q with
  | zero => exact node _ hq
  | succ n ih =>
    by_cases ex : ∃p,unary T q p
    · rw [trail,if_pos ex]
      refine ⟨node _ hq,(width_spec F (up_spec ex)).1,?_⟩
      rw [descend_eq F ex]
      exact ih _ (up_spec ex).2.1
    · rw [trail,if_neg ex]; exact node _ hq

private theorem mem_to_reach {T v} (F : Data T v) (n q x : ℕ)
    (hx : x∈labels q (trail T q n)) : Relation.ReflTransGen (unary T) q x := by
  induction n generalizing q with
  | zero => have eq : x=q := by simpa [trail,labels] using hx
            exact eq ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    by_cases ex : ∃p,unary T q p
    · rw [trail,if_pos ex,labels,descend_eq F ex] at hx
      rcases List.mem_cons.mp hx with eq | h
      · exact eq ▸ Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (up_spec ex) (ih _ h)
    · have eq : x=q := by simpa [trail,ex,labels] using hx
      exact eq ▸ Relation.ReflTransGen.refl

private theorem reach_mem {T v} (F : Data T v) (n q x : ℕ)
    (room : T.sup id-q≤n) (h : Relation.ReflTransGen (unary T) q x) :
    x∈labels q (trail T q n) := by
  induction n generalizing q with
  | zero =>
    rcases h.cases_head with eq|⟨z,edge,_⟩
    · simp [eq,trail,labels]
    · have inc := grows F edge
      have bound : z≤T.sup id := Finset.le_sup (f:=id) edge.2.1
      omega
  | succ n ih =>
    rcases h.cases_head with eq|⟨z,edge,rest⟩
    · subst x
      by_cases ex : ∃p,unary T q p <;> simp [trail,ex,labels]
    · have ex : ∃p,unary T q p := ⟨z,edge⟩
      rw [trail,if_pos ex,labels,descend_eq F ex,up_eq F edge]
      apply List.mem_cons_of_mem
      exact ih z (by have := grows F edge; omega) rest

theorem trail_coverage {T v q x} (F : Data T v) :
    x∈labels q (trail T q (T.sup id)) ↔ Relation.ReflTransGen (unary T) q x :=
  ⟨mem_to_reach F _ _ _,reach_mem F _ _ _ (by omega)⟩

private theorem leaf_unique {T : Finset ℕ} {l k x : ℕ}
    (hl : leaf T l) (hk : leaf T k) (a : Relation.ReflTransGen (unary T) l x)
    (b : Relation.ReflTransGen (unary T) k x) : l=k := by
  induction a with
  | refl =>
    rcases b.cases_tail with eq | ⟨c,_,edge⟩
    · exact eq
    · exact (hl.2 c edge.1 edge.2.2.1).elim
  | tail before edge ih =>
    rcases b.cases_tail with eq | ⟨c,path,last⟩
    · subst k
      exact (hk.2 _ edge.1 edge.2.2.1).elim
    · have same := edge.2.2.2 c last.1 last.2.2.1
      rw [same] at path
      exact ih path

private theorem reach_le {T v l x} (F : Data T v)
    (a : Relation.ReflTransGen (unary T) l x) : l≤x := by
  induction a with
  | refl => rfl
  | tail before edge ih => exact ih.trans (grows F edge).le

theorem labels_nodup {T v} (F : Data T v) (n q : ℕ) : (labels q (trail T q n)).Nodup := by
  induction n generalizing q with
  | zero => simp [trail,labels]
  | succ n ih =>
    by_cases ex : ∃p,unary T q p
    · rw [trail,if_pos ex,labels,descend_eq F ex,List.nodup_cons]
      exact ⟨fun h => (grows F (up_spec ex)).not_ge (reach_le F (mem_to_reach F _ _ _ h)), ih _⟩
    · simp [trail,ex,labels]

def start (v s : ℕ) := 2^s*256^v-1

noncomputable def slot (T : Finset ℕ) (v s : ℕ) : Option (List ℕ) :=
  if leaf T (start v s) then some (trail T (start v s) (T.sup id)) else none

theorem slot_integer {T v} (F : Data T v) (s : ℕ) : integerLeaf v s (slot T v s) := by
  unfold slot
  split_ifs with h
  · exact trail_integer F _ _ h.1
  · trivial

def premerge (T : Finset ℕ) (x : ℕ) :=
  ∃l, leaf T l ∧ Relation.ReflTransGen (unary T) l x

def inSlot (T : Finset ℕ) (v s x : ℕ) :=
  ∃bs, slot T v s=some bs ∧ x∈labels (start v s) bs

theorem slot_char {T v} (F : Data T v) (s x : ℕ) :
    inSlot T v s x ↔ leaf T (start v s) ∧ Relation.ReflTransGen (unary T) (start v s) x := by
  classical
  by_cases h : leaf T (start v s)
  · simp [inSlot,slot,h,trail_coverage F]
  · simp [inSlot,slot,h]

private theorem start_injective (v : ℕ) : Function.Injective (start v) := by
  intro s t eq
  have ps : 0<2^s*256^v := by positivity
  have pt : 0<2^t*256^v := by positivity
  unfold start at eq
  have same : 2^s*256^v=2^t*256^v := by omega
  exact Nat.pow_right_injective (by decide : 2≤2) (Nat.eq_of_mul_eq_mul_right (by positivity) same)

theorem exact_partition {T v} (F : Data T v) (x : ℕ) :
    premerge T x ↔ ∃!s : ℕ, s%2=1 ∧ inSlot T v s x := by
  constructor
  · rintro ⟨l,hl,reach⟩
    obtain ⟨s,odd,eq⟩ := leaf_form F hl
    have e : start v s=l := by unfold start; omega
    refine ⟨s,⟨odd,(slot_char F _ _).mpr (by rw [e]; exact ⟨hl,reach⟩)⟩,?_⟩
    intro t ht
    obtain ⟨htl,htr⟩ := (slot_char F _ _).mp ht.2
    exact start_injective v ((leaf_unique htl hl htr reach).trans e.symm)
  · rintro ⟨s,⟨_,h⟩,_⟩
    exact ⟨_,(slot_char F _ _).mp h⟩

theorem slot_bound {T v s} (_F : Data T v) (h : leaf T (start v s)) :
    s ≤ T.sup id+1 := by
  have ple : s≤2^s := s.lt_two_pow_self.le
  have scale : 1≤256^v := Nat.pow_pos (by decide : 0<256)
  have sm := Nat.mul_le_mul_left (2^s) scale
  have bm : start v s≤T.sup id := Finset.le_sup (f:=id) h.1
  unfold start at bm
  simp only [Nat.mul_one] at sm
  omega

/-- Canonical weight of every pre-merge vertex, using its actual unary path. -/
noncomputable def weight (T : Finset ℕ) (v : ℕ) : ℚ :=
  later (slot T v) 1 (T.sup id+3)

theorem canonical_gap {T v} (F : Data T v) (rem : v%3≠0) (below : weight T v<1) :
    weight T v ≤ 383/384 :=
  full_integer_gap v rem (slot T v) (slot_integer F) (T.sup id) below

theorem canonical_exclusion {T v} (F : Data T v) (big : 5≤v) (rem : v%3≠0)
    (below : weight T v<1) : ¬(1-12/(256:ℚ)^v≤weight T v) :=
  incompatible_near_one v big rem (slot T v) (slot_integer F) (T.sup id) below

#print axioms exact_partition
#print axioms labels_nodup
#print axioms canonical_exclusion
end CanonicalPremerge

namespace CanonicalPremerge

def edge (T : Finset ℕ) (c p : ℕ) := c∈T ∧ p∈T ∧ c∣p+1

/-- Exact first merge above a selected leaf, followed by any number of ordinary
ancestors. Its child c is reached from that leaf exclusively via singleton shifts. -/
def afterMerge (T : Finset ℕ) (x : ℕ) :=
  ∃l c d z, leaf T l ∧ Relation.ReflTransGen (unary T) l c ∧ c≠d ∧
    edge T c z ∧ edge T d z ∧ Relation.ReflTransGen (edge T) z x

private theorem edge_grows {T v c p} (F : Data T v) (h : edge T c p) : c<p := by
  obtain ⟨hc,hp,k,eq⟩ := h
  have pp := (F.label p hp).2.2.2
  have cp := (F.label c hc).2.2.2
  have large := (F.label c hc).2.1
  have kk : 2≤k := by
    by_contra! no
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · simp at eq
    · simp only [Nat.mul_one] at eq; omega
  have le := Nat.mul_le_mul_left c kk
  omega

theorem cover {T v} (F : Data T v) (x : ℕ) (hx : x∈T) : premerge T x ∨ afterMerge T x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases any : ∃c∈T,c∣x+1
    · obtain ⟨c,hc,cd⟩ := any
      have e : edge T c x := ⟨hc,hx,cd⟩
      rcases ih c (edge_grows F e) hc with ⟨l,hl,walk⟩ | ⟨l,j,d,z,hl,walk,diff,one,two,path⟩
      · by_cases only : ∀d∈T,d∣x+1 → d=c
        · exact Or.inl ⟨l,hl,walk.tail ⟨hc,hx,cd,only⟩⟩
        · push Not at only
          obtain ⟨d,hd,dd,diff⟩ := only
          exact Or.inr ⟨l,c,d,x,hl,walk,diff.symm,e,⟨hd,hx,dd⟩,Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨l,j,d,z,hl,walk,diff,one,two,path.tail e⟩
    · exact Or.inl ⟨x,⟨hx,fun c hc h => any ⟨c,hc,h⟩⟩,Relation.ReflTransGen.refl⟩

private theorem excludes_merge {T : Finset ℕ} {l x c d z : ℕ} (hl : leaf T l)
    (diff : c≠d) (one : edge T c z) (two : edge T d z)
    (walk : Relation.ReflTransGen (unary T) l x) (above : Relation.ReflTransGen (edge T) z x) :
    False := by
  induction walk with
  | refl =>
    rcases above.cases_tail with eq | ⟨k,_,last⟩
    · subst z; exact hl.2 c one.1 one.2.2
    · exact hl.2 k last.1 last.2.2
  | tail prev oneStep ih =>
    rcases above.cases_tail with eq | ⟨k,path,last⟩
    · subst z
      exact diff ((oneStep.2.2.2 c one.1 one.2.2).trans (oneStep.2.2.2 d two.1 two.2.2).symm)
    · have same := oneStep.2.2.2 k last.1 last.2.2
      rw [same] at path
      exact ih path

theorem partition_first_merge {T v} (F : Data T v) {x : ℕ} (hx : x∈T) :
    ¬premerge T x ↔ afterMerge T x := by
  constructor
  · exact fun no => (cover F x hx).resolve_left no
  · rintro ⟨_,c,d,z,_,_,diff,one,two,above⟩ ⟨l,hl,walk⟩
    exact excludes_merge hl diff one two walk above

#print axioms partition_first_merge
end CanonicalPremerge

/- Supply facts from the published original-balance reduction. -/
namespace PremergeSupplyCopy
open Finset
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h


end PremergeSupplyCopy
open Finset
open PremergeSupplyCopy (facts S_sq)

namespace PremergeFibreCopy

/-- Root a fibre at the ordinary primes dividing F and close downwards along
all ordinary prime divisors of each shift. -/
noncomputable def descendants (P : Finset ℕ) (F : ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun p => ∃ r∈P, r∣F ∧
    Relation.ReflTransGen (fun x y => x∈P ∧ y∈P ∧ y∣x+1) r p)


end PremergeFibreCopy

namespace CanonicalPremerge
open PremergeFibreCopy

/-- The original balance supplies all forest hypotheses. The only analytic input
here is that every ordinary fibre prime is larger than X. Zero actual 257 charge
rules out the distinguished prime in every local shift. -/
theorem data_of_unmarked_balance {a e G v : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (big : 5≤v) (size : ∀q∈descendants P G,256^v<q)
    (uncharged : (∑q∈descendants P G,(q+1).factorization 257)=0) :
    Data (descendants P G) v := by
  classical
  let T := descendants P G
  have sub : T⊆P := Finset.filter_subset _ _
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have excl {p : ℕ} (hp : p∈P) : p∉({257}:Finset ℕ) := by simpa using (hP p hp).2.2
  obtain ⟨shift,_,own,_,_,sq,_,_⟩ := PremergeSupplyCopy.facts primeP core bal
  have no257 (q : ℕ) (hq : q∈T) : ¬257∣q+1 := by
    intro dvd
    have one := (hz.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp dvd
    change 1≤(q+1).factorization 257 at one
    have bound := Finset.single_le_sum (s:=T) (f:=fun q : ℕ => (q+1).factorization 257)
      (fun _ _ => Nat.zero_le _) hq
    change (∑q∈T,(q+1).factorization 257)=0 at uncharged
    omega
  have closure (p : ℕ) (hp : p∈T) (r : ℕ) (hr : r.Prime) (r2 : r≠2)
      (dv : r∣p+1) : r∈T := by
    have r257 : r≠257 := fun eq => no257 p hp (eq ▸ dv)
    have rP := shift r hr r2 (by simpa using r257) p (sub hp) dv
    obtain ⟨pP,b,hb,bG,walk⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨rP,b,hb,bG,walk.tail ⟨pP,rP,dv⟩⟩
  have xbig : 15015<256^v := by
    have pow := Nat.pow_le_pow_right (by decide : 0<256) big
    norm_num at pow
    omega
  refine ⟨?_,closure,?_,?_⟩
  · intro p hp
    have prime := (hP p (sub hp)).1
    have above := size p hp
    refine ⟨prime,by omega,above,?_⟩
    have no0 : p%3≠0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    by_contra! h
    have dz : 3∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have inside := closure p hp 3 (by decide) (by decide) dz
    have small := size 3 inside
    omega
  · intro q hq p hp
    exact sq q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (excl (sub hq)) p (sub hp)
  · intro q hq p hp z hz' d1 d2
    exact own q (hP q (sub hq)).1 (hP q (sub hq)).2.1 (excl (sub hq)) p (sub hp) z (sub hz') d1 d2

#print axioms data_of_unmarked_balance
end CanonicalPremerge

namespace CanonicalPremerge

theorem slot_is_indexed {T v s x} (F : Data T v) (h : inSlot T v s x) :
    ∃i : ℕ, i<T.sup id+3 ∧ s=1+2*i := by
  have le := (slot_char F _ _).mp h
  obtain ⟨t,odd,eq⟩ := leaf_form F le.1
  have same : start v t=start v s := by unfold start at *; omega
  have equal := start_injective v same
  have bound := slot_bound F le.1
  exact ⟨s/2,by omega,by omega⟩

#print axioms slot_is_indexed
end CanonicalPremerge

namespace CanonicalPremerge

theorem inSlot_mem {T v s x} (F : Data T v) (h : inSlot T v s x) : x∈T := by
  obtain ⟨hl,walk⟩ := (slot_char F _ _).mp h
  rcases walk.cases_tail with eq|⟨c,_,last⟩
  · exact eq ▸ hl.1
  · exact last.2.1

def firstMerge (T : Finset ℕ) (l c z : ℕ) :=
  leaf T l ∧ Relation.ReflTransGen (unary T) l c ∧ edge T c z ∧
    ∃d, c≠d ∧ edge T d z

private theorem stop {T v l c z} (F : Data T v) (h : firstMerge T l c z) :
    ¬∃y,unary T c y := by
  obtain ⟨_,_,ce,d,diff,de⟩ := h
  rintro ⟨y,branch⟩
  have same := F.owner c ce.1 y branch.2.1 z ce.2.1 branch.2.2.1 ce.2.2
  subst y
  exact diff (branch.2.2.2 d de.1 de.2.2).symm

private theorem singleton_end_unique {T v l c d} (F : Data T v)
    (p : Relation.ReflTransGen (unary T) l c) (q : Relation.ReflTransGen (unary T) l d)
    (ec : ¬∃w,unary T c w) (ed : ¬∃w,unary T d w) : c=d := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases q.cases_head with eq|⟨w,h,_⟩
    · exact eq
    · exact (ec ⟨w,h⟩).elim
  | head e rest ih =>
    rcases q.cases_head with eq|⟨w,other,tailPath⟩
    · subst d; exact (ed ⟨_,e⟩).elim
    · have same := (up_eq F e).symm.trans (up_eq F other)
      rw [←same] at tailPath
      exact ih tailPath

/-- A leaf has at most one first merge and one unary child adjacent to that merge. -/
theorem firstMerge_unique {T v l c z d w} (F : Data T v)
    (h : firstMerge T l c z) (k : firstMerge T l d w) : c=d ∧ z=w := by
  have same := singleton_end_unique F h.2.1 k.2.1 (stop F h) (stop F k)
  subst d
  exact ⟨rfl,F.owner c h.2.2.1.1 z h.2.2.1.2.1 w k.2.2.1.2.1 h.2.2.1.2.2 k.2.2.1.2.2⟩

/-- Single upward map valid past arbitrary later mergers. Values beyond the
forest continue growing and contribute no new membership claims. -/
noncomputable def parent (T : Finset ℕ) (q : ℕ) :=
  if h : ∃p,edge T q p then h.choose else 2*q

theorem parent_eq {T v c p} (F : Data T v) (e : edge T c p) : parent T c=p := by
  have h : ∃p,edge T c p := ⟨p,e⟩
  have u := h.choose_spec
  simpa only [parent,dif_pos h] using F.owner c e.1 _ u.2.1 _ e.2.1 u.2.2 e.2.2

theorem parent_doubles {T v} (F : Data T v) (c : ℕ) : 2*(c-1)≤parent T c-1 := by
  by_cases ex : ∃p,edge T c p
  · obtain ⟨p,e⟩ := ex
    rw [parent_eq F e]
    have grow := edge_grows F e
    obtain ⟨k,eq⟩ := e.2.2
    have two : 2≤k := by
      by_contra! no
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · simp at eq
      · simp only [Nat.mul_one] at eq; omega
    have := Nat.mul_le_mul_left c two
    omega
  · simp only [parent,dif_neg ex]
    omega

theorem full_ancestry {T v l x} (F : Data T v) (h : Relation.ReflTransGen (edge T) l x) :
    ∃n : ℕ,(parent T)^[n] l=x := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail path step ih =>
    obtain ⟨n,eq⟩ := ih
    exact ⟨n+1,by rw [Function.iterate_succ_apply',eq,parent_eq F step]⟩

#print axioms firstMerge_unique
#print axioms parent_doubles
#print axioms full_ancestry
end CanonicalPremerge

namespace CanonicalPremerge

theorem firstMerge_size {T v l c z} (F : Data T v) (h : firstMerge T l c z) :
    2*256^v*l ≤ z-1 := by
  obtain ⟨hl,walk,one,d,diff,two⟩ := h
  have cpr := F.label c one.1
  have dpr := F.label d two.1
  have zpr := F.label z one.2.1
  have cd := ((Nat.coprime_primes cpr.1 dpr.1).mpr diff).mul_dvd_of_dvd_of_dvd one.2.2 two.2.2
  have c2 : (2:ℕ)≠c := by have := cpr.2.1; omega
  have d2 : (2:ℕ)≠d := by have := dpr.2.1; omega
  have z2 : z≠2 := by have := zpr.2.1; omega
  have cop : Nat.Coprime 2 (c*d) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes Nat.prime_two cpr.1).mpr c2,(Nat.coprime_primes Nat.prime_two dpr.1).mpr d2⟩
  have ev : 2∣z+1 := by
    obtain ⟨k,hk⟩ := zpr.1.odd_of_ne_two z2
    exact ⟨k+1,by omega⟩
  have low := Nat.le_of_dvd (Nat.succ_pos z) (cop.mul_dvd_of_dvd_of_dvd ev cd)
  have lc := reach_le F walk
  have big := dpr.2.2.1
  have lpos := (F.label l hl.1).2.1
  have lower := Nat.mul_le_mul lc (show 256^v+1≤d by omega)
  nlinarith [Nat.sub_add_cancel (show 1≤z by have := zpr.1.pos; omega)]

#print axioms firstMerge_size
end CanonicalPremerge

namespace CanonicalPremerge

noncomputable def slotSet (T : Finset ℕ) (v s : ℕ) : Finset ℕ :=
  match slot T v s with
  | none => ∅
  | some bs => (labels (start v s) bs).toFinset

private theorem slotSet_iff {T v s x} : x∈slotSet T v s ↔ inSlot T v s x := by
  cases e : slot T v s <;> simp [slotSet,inSlot,e]

theorem sum_premerge {T v} (F : Data T v) (f : ℕ → ℚ) :
    ∑x∈T.filter (premerge T),f x =
      ∑i∈Finset.range (T.sup id+3),∑x∈slotSet T v (1+2*i),f x := by
  classical
  let group (i : ℕ) := slotSet T v (1+2*i)
  have eq : T.filter (premerge T) = (Finset.range (T.sup id+3)).biUnion group := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,⟨_,slotMem⟩,_⟩ := (exact_partition F x).mp (Finset.mem_filter.mp hx).2
      obtain ⟨i,il,ei⟩ := slot_is_indexed F slotMem
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr il,slotSet_iff.mpr (ei ▸ slotMem)⟩
    · intro hx
      obtain ⟨i,_,mem⟩ := Finset.mem_biUnion.mp hx
      have m : inSlot T v (1+2*i) x := slotSet_iff.mp mem
      exact Finset.mem_filter.mpr ⟨inSlot_mem F m,_,(slot_char F _ _).mp m⟩
  rw [eq]
  apply Finset.sum_biUnion
  intro i hi j hj diff
  apply Finset.disjoint_left.mpr
  intro x xi xj
  obtain ⟨li,ri⟩ := (slot_char F _ _).mp (slotSet_iff.mp xi)
  obtain ⟨lj,rj⟩ := (slot_char F _ _).mp (slotSet_iff.mp xj)
  have eq := start_injective v (leaf_unique li lj ri rj)
  exact diff (by omega)

theorem later_sum (p : ℕ → Option (List ℕ)) (s n : ℕ) :
    later p s n=∑i∈Finset.range n,mass (s+2*i) (p (s+2*i)) := by
  induction n generalizing s with
  | zero => simp [later]
  | succ n ih =>
    rw [later,ih,Finset.sum_range_succ']
    simp only [Nat.mul_zero,Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show s+2+2*i=s+2*(i+1) by omega]

#print axioms sum_premerge
#print axioms later_sum
end CanonicalPremerge

namespace PremergeNumeric
open Finset

/-- A product of factors 1+t and their reciprocals lies between 1-s and
1/(1-s), where s is the sum of the nonnegative perturbations. -/
theorem signed_product {ι : Type*} (S : Finset ι) (t f : ι → ℚ)
    (nonneg : ∀i∈S,0≤t i)
    (forms : ∀i∈S,f i=1+t i ∨ f i=(1+t i)⁻¹)
    (small : (∑i∈S,t i)<1) :
    1-(∑i∈S,t i) ≤ ∏i∈S,f i ∧ (∏i∈S,f i)≤1/(1-∑i∈S,t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi] at small ⊢
    rw [prod_insert hi]
    have x := nonneg i (mem_insert_self ..)
    have z := sum_nonneg (s:=S) (f:=t) (fun j hj => nonneg j (mem_insert_of_mem hj))
    have h := ih (fun j hj => nonneg j (mem_insert_of_mem hj))
      (fun j hj => forms j (mem_insert_of_mem hj)) (by linarith)
    have unit : 0<1+t i := by linarith
    have lo : 1-t i ≤ f i := by
      rcases forms i (mem_insert_self ..) with eq|eq
      · rw [eq]; linarith
      · rw [eq,←one_div,le_div_iff₀ unit]; nlinarith [sq_nonneg (t i)]
    have upper : f i ≤ 1+t i := by
      rcases forms i (mem_insert_self ..) with eq|eq
      · exact eq.le
      · rw [eq,←one_div,div_le_iff₀ unit]; nlinarith [sq_nonneg (t i)]
    have posprod : 0≤∏j∈S,f j := by linarith [h.1]
    constructor
    · have cmp := mul_le_mul lo h.1 (by linarith) (by linarith : 0≤f i)
      nlinarith [mul_nonneg x z]
    · apply (le_div_iff₀ (by linarith)).mpr
      have cmp := mul_le_mul_of_nonneg_right upper posprod
      have top := (le_div_iff₀ (by linarith)).mp h.2
      calc (f i*(∏j∈S,f j))*(1-(t i+∑j∈S,t j)) ≤
              ((1+t i)*(∏j∈S,f j))*(1-(t i+∑j∈S,t j)) :=
                mul_le_mul_of_nonneg_right cmp (by linarith)
           _ ≤ (∏j∈S,f j)*(1-∑j∈S,t j) := by
              have loss : (1+t i)*(1-(t i+∑j∈S,t j))≤1-∑j∈S,t j := by
                nlinarith [sq_nonneg (t i),mul_nonneg x z]
              nlinarith [mul_le_mul_of_nonneg_left loss posprod]
           _ ≤ 1 := top

#print axioms signed_product

private theorem euler_linear {ι : Type*} (P : Finset ι) (r : ι → ℚ)
    (pos : ∀ q ∈ P, 0 ≤ r q) : 1+(∑ q ∈ P, r q) ≤ ∏ q ∈ P, (1+r q) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P h ih =>
    rw [sum_insert h,prod_insert h]
    have r0 := pos q (mem_insert_self ..)
    have old := fun t ht => pos t (mem_insert_of_mem ht)
    have lin := ih old
    have s0 := sum_nonneg old
    nlinarith [mul_nonneg r0 s0, mul_le_mul_of_nonneg_left lin (show 0 ≤ 1+r q by linarith)]

/-- The two geometric path estimates suffice to put the dyadic weight
within 4/X of one, uniformly in the number of branches. -/
theorem path_weight_window {ι : Type*} (P : Finset ι) (r : ι → ℚ)
    (pos : ∀ q ∈ P, 0 ≤ r q) {u W : ℚ} (up : 0 < u) (small : u ≤ 1/256)
    (lo : 1+u-3*u^5 ≤ ∏ q ∈ P,(1+r q)) (hi : (∏ q ∈ P,(1+r q)) < 1+u)
    (pre : W*u ≤ ∑ q ∈ P, r q)
    (cover : (∑ q ∈ P,r q)*(1-u) ≤ W*u+u^2) :
    1-4*u ≤ W ∧ W < 1 := by
  let A := ∑ q ∈ P, r q
  let M := ∏ q ∈ P,(1+r q)
  have linear : 1+A ≤ M := euler_linear P r pos
  have au : A < u := by linarith
  have a0 : 0 ≤ A := sum_nonneg pos
  have product := (signed_product P r (fun q => 1+r q) pos (fun _ _ => Or.inl rfl)
    (show A < 1 by linarith)).2
  have mulBound : M*(1-A) ≤ 1 := (le_div_iff₀ (show 0 < 1-A by linarith)).mp product
  have ma : M*A ≤ (1+u)*A := mul_le_mul_of_nonneg_right hi.le a0
  have ua : u*A ≤ u*u := mul_le_mul_of_nonneg_left au.le up.le
  have p3 : u^3 ≤ (1/256:ℚ)^3 := pow_le_pow_left₀ up.le small 3
  have err : 3*u^5 ≤ u^2 := by
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-3*u^3 by norm_num at p3; linarith)]
  change 1+u-3*u^5 ≤ M at lo
  change A*(1-u) ≤ W*u+u^2 at cover
  change W*u ≤ A at pre
  constructor
  · apply (mul_le_mul_iff_left₀ up).mp
    nlinarith [mulBound,ma,ua]
  · apply (mul_lt_mul_iff_left₀ up).mp
    nlinarith

#print axioms path_weight_window

/-- A pre-merge prefix estimate and a first-merge cover rule out a
nonsquarefree uncharged odd-support fibre once the finite table is supplied. -/
theorem forest_window_contradiction {ι : Type*} (P : Finset ι) (r : ι → ℚ)
    (pos : ∀ q ∈ P, 0 ≤ r q) {X W L H : ℚ} (large : 1536 < X)
    (massLo : 1+1/X-3*(1/X)^5 ≤ ∏q∈P,(1+r q))
    (massHi : (∏q∈P,(1+r q)) < 1+1/X)
    (partition : (∑q∈P,r q)=L+H) (mergedNonneg : 0 ≤ H)
    (preLo : W/X ≤ L) (preHi : L*(X-1) ≤ W)
    (merged : H ≤ 1/(X*(X-1))) (table : W<1 → W≤383/384) : False := by
  have xp : 0<X := by linarith
  have xm : 0<X-1 := by linarith
  have small : 1/X ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have low : W*(1/X) ≤ ∑q∈P,r q := by rw [partition]; simpa [div_eq_mul_inv] using (by linarith : W/X ≤ L+H)
  have high : (∑q∈P,r q)*(1-1/X) ≤ W*(1/X)+(1/X)^2 := by
    have budget := (le_div_iff₀ (mul_pos xp xm)).mp merged
    rw [partition]
    field_simp [xp.ne']
    nlinarith [mul_le_mul_of_nonneg_right preHi xp.le]
  obtain ⟨l,h⟩ := path_weight_window P r pos (one_div_pos.mpr xp) small massLo massHi low high
  have t := table h
  have eps : 4*(1/X) < 1/384 := by
    field_simp [xp.ne']
    linarith
  linarith
#print axioms forest_window_contradiction
end PremergeNumeric
namespace CanonicalPremerge
open FibreByteTable Finset
private theorem row_bounds {X : ℕ} (big : 1<X) (bs : List ℕ) (q s : ℕ)
    (ip : integerPath q bs) (nd : (labels q bs).Nodup)
    (lo : 2^s*(X-1)+1 ≤ q) (hi : q ≤ 2^s*X) :
    pathMass s bs/(X:ℚ) ≤ ∑p∈(labels q bs).toFinset, 1/(p:ℚ) ∧
    (∑p∈(labels q bs).toFinset, 1/(p:ℚ))*((X:ℚ)-1) ≤ pathMass s bs := by
  have pt {p t : ℕ} (l : 2^t*(X-1)+1 ≤ p) (h : p≤2^t*X) :
      delta t/(X:ℚ) ≤ 1/(p:ℚ) ∧ (1/(p:ℚ))*((X:ℚ)-1) ≤ delta t := by
    have pos : 0<(p:ℚ) := by exact_mod_cast (show 0<p by omega)
    have up : (p:ℚ)≤(2:ℚ)^t*X := by exact_mod_cast h
    have dn : (2:ℚ)^t*((X-1:ℕ):ℚ) ≤ p := by exact_mod_cast (show 2^t*(X-1)≤p by omega)
    rw [Nat.cast_sub (show 1≤X by omega),Nat.cast_one] at dn
    simp only [delta,div_pow,one_pow,div_div]
    constructor
    · exact one_div_le_one_div_of_le pos up
    · rw [one_div_mul_eq_div]
      apply (div_le_div_iff₀ pos (by positivity)).mpr
      simpa only [one_mul,mul_one,mul_comm] using dn
  induction bs generalizing q s with
  | nil => simpa [labels,pathMass] using pt lo hi
  | cons b bs ih =>
    obtain ⟨_,odd,tail⟩ := ip
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have ne : q ∉ (labels (2^b*q-1) bs).toFinset := by simpa using fresh
    have bp : 2 ≤ 2^b := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (by omega)
    have a := Nat.mul_le_mul_left (2^b) lo
    have h := Nat.mul_le_mul_left (2^b) hi
    rw [Nat.mul_add,Nat.mul_one] at a
    have lower : 2^(s+b)*(X-1)+1 ≤ 2^b*q-1 := by
      rw [Nat.add_comm s b,pow_add,Nat.mul_assoc]
      omega
    have upper : 2^b*q-1 ≤ 2^(s+b)*X := by
      rw [Nat.add_comm s b,pow_add,Nat.mul_assoc]
      omega
    have tailBound := ih _ _ tail nd' lower upper
    obtain ⟨a1,a2⟩ := pt lo hi
    simp only [labels,List.toFinset_cons,sum_insert ne,pathMass,add_div,add_mul]
    exact ⟨add_le_add a1 tailBound.1,add_le_add a2 tailBound.2⟩

theorem actual_row_bounds {T v} (F : Data T v) (big : 1<256^v) (s : ℕ) (sp : 0<s) :
    mass s (slot T v s)/(256^v:ℕ) ≤ ∑p∈slotSet T v s,1/(p:ℚ) ∧
    (∑p∈slotSet T v s,1/(p:ℚ))*(((256^v:ℕ):ℚ)-1) ≤ mass s (slot T v s) := by
  classical
  by_cases yes : leaf T (start v s)
  · have eq : slot T v s=some (trail T (start v s) (T.sup id)) := by simp [slot,yes]
    have pow : 2 ≤ 2^s := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) sp
    have scale : 2^s*(256^v-1)+2^s=2^s*256^v := by
      rw [← Nat.mul_succ]; congr 1; omega
    have lo : 2^s*(256^v-1)+1 ≤ start v s := by unfold start; omega
    simpa only [slotSet,eq,mass] using row_bounds big _ _ s (trail_integer F _ _ yes.1)
      (labels_nodup F _ _) lo (by unfold start; omega)
  · simp [slotSet,slot,yes,mass]
#print axioms actual_row_bounds
end CanonicalPremerge

namespace CanonicalPremerge
open FibreByteTable Finset
/-- Sum over the actual partition into distinct pre-merge paths. -/
theorem unary_reciprocals {T v} (F : Data T v) (big : 1<256^v) :
    weight T v/((256^v:ℕ):ℚ) ≤ ∑p∈T.filter (premerge T),1/(p:ℚ) ∧
    (∑p∈T.filter (premerge T),1/(p:ℚ))*(((256^v:ℕ):ℚ)-1) ≤ weight T v := by
  classical
  rw [sum_premerge F]
  unfold weight
  rw [later_sum,Finset.sum_div,Finset.sum_mul]
  exact ⟨sum_le_sum (fun i _ => (actual_row_bounds F big (1+2*i) (by omega)).1),
    sum_le_sum (fun i _ => (actual_row_bounds F big (1+2*i) (by omega)).2)⟩
#print axioms unary_reciprocals
end CanonicalPremerge
namespace CanonicalPremerge
open Finset
/-- Total reciprocal contribution of all non-unary vertices, allowing
arbitrary branching, obtained from the exact first-merge partition. -/
theorem merged_reciprocals {T v} (F : Data T v) (big : 1 < 256^v) :
    ∑ p ∈ T.filter (fun x => ¬premerge T x), 1/(p:ℚ) ≤
      2/((2*(256^v)*(256^v-1):ℕ):ℚ) := by
  classical
  let X : ℕ := 256^v
  let B := 2*X*(X-1)
  let E (s : ℕ) := ∃ z c, firstMerge T (start v s) c z
  let L := (range (T.sup id+2)).filter (fun s => 0<s ∧ E s)
  let z (s : ℕ) := if h : E s then h.choose else 0
  have witness (s) (hs : E s) : ∃c, firstMerge T (start v s) c (z s) := by
    simpa [z,hs] using hs.choose_spec
  have bp : 0<B := Nat.mul_pos (Nat.mul_pos (by decide) (by omega : 0<X)) (by omega : 0<X-1)
  apply MergedPathEstimate.iterate_sum (L:=L) z (parent T) bp
    (fun s hs => (mem_filter.mp hs).2.1)
  · intro s hs
    obtain ⟨_,sp,live⟩ := mem_filter.mp hs
    obtain ⟨c,first⟩ := witness s live
    have sz := firstMerge_size F first
    have pos : 0<2^s*X := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have leafEq : start v s+1=2^s*X := by unfold start; change 2^s*X-1+1=_; omega
    have rem : X-1+1=X := by omega
    have scale : 2^s*(X-1)+2^s=2^s*X := by rw [← Nat.mul_succ]; exact congrArg _ rem
    have ple : 2≤2^s := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) sp
    have low : 2^s*(X-1) ≤ start v s := by omega
    have ge := Nat.mul_le_mul_left (2*X) low
    change 2*X*start v s ≤ z s-1 at sz
    have strict : 0<2*X*start v s := Nat.mul_pos (by positivity) (by omega)
    dsimp [B]
    nlinarith [ge,sz,show z s-1+1=z s by omega]
  · exact parent_doubles F
  · intro p hp
    obtain ⟨mem,no⟩ := mem_filter.mp hp
    obtain ⟨l,c,d,w,hl,u,cd,ce,de,up⟩ := (partition_first_merge F mem).mp no
    obtain ⟨s,sp,eq⟩ := leaf_form F hl
    have leafE : start v s=l := by unfold start; omega
    have f : firstMerge T (start v s) c w := by rw [leafE]; exact ⟨hl,u,ce,d,cd,de⟩
    have ex : E s := ⟨w,c,f⟩
    have bd := slot_bound F (show leaf T (start v s) by rwa [leafE])
    have sl : s∈L := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ex⟩
    obtain ⟨c',fl⟩ := witness s ex
    have same := (firstMerge_unique F fl f).2
    exact ⟨s,sl,by rw [same]; exact full_ancestry F up⟩
#print axioms merged_reciprocals
end CanonicalPremerge
namespace CanonicalPremerge
open Finset
/-- An ordinary forest satisfying the uncharged balance conditions cannot
lie in the cyclotomic mass window of an odd-sign nonsquarefree index. -/
theorem nonsquarefree_impossible {T v} (F : Data T v) (big : 5≤v) (rem : v%3≠0)
    (massLo : 1+1/(256:ℚ)^v-3*(1/(256:ℚ)^v)^5 ≤ ∏q∈T,(1+1/(q:ℚ)))
    (massHi : (∏q∈T,(1+1/(q:ℚ))) < 1+1/(256:ℚ)^v) : False := by
  classical
  let X : ℕ := 256^v
  have size : 1536<X := by
    have h := Nat.pow_le_pow_right (n:=256) (by decide) big
    dsimp [X]
    omega
  have xpos : 1<X := by omega
  let L := ∑q∈T.filter (premerge T),1/(q:ℚ)
  let H := ∑q∈T.filter (fun x => ¬premerge T x),1/(q:ℚ)
  have pre := unary_reciprocals F xpos
  have merge := merged_reciprocals F xpos
  have cast : ((X:ℕ):ℚ)=(256:ℚ)^v := by simp [X]
  apply PremergeNumeric.forest_window_contradiction T (fun q => 1/(q:ℚ))
    (fun _ _ => by positivity) (W:=weight T v) (L:=L) (H:=H) (X:=(X:ℚ))
  · exact_mod_cast size
  · simpa only [cast] using massLo
  · simpa only [cast] using massHi
  · exact (sum_filter_add_sum_filter_not T (premerge T) (fun q => 1/(q:ℚ))).symm
  · exact sum_nonneg (fun _ _ => by positivity)
  · exact pre.1
  · exact pre.2
  · have xx : (0:ℚ)<X := by exact_mod_cast (show 0<X by omega)
    have xm : (0:ℚ)<(X:ℚ)-1 := sub_pos.mpr (by exact_mod_cast xpos)
    change H ≤ 2/((2*X*(X-1):ℕ):ℚ) at merge
    apply merge.trans_eq
    push_cast [Nat.cast_sub (show 1≤X by omega)]
    field_simp
    <;> ring
  · exact canonical_gap F rem
#print axioms nonsquarefree_impossible
end CanonicalPremerge
