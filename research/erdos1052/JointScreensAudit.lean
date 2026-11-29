import JointIndexFilter
import JointNatScreen
import JointSearchGroups
import RepeatedBaseJoint
import JointArcTable


/- Six dyadic blocks for 257^j/256^j. The endpoint growth argument follows
the checked RepeatedSource257 dyadic table. -/
namespace JointSearch

def block (j : ℕ) : ℕ :=
  if j≤177 then 0 else if j≤355 then 1 else if j≤533 then 2 else
  if j≤711 then 3 else if j≤888 then 4 else 5

private theorem growMantissa {a b d : ℕ} (h:a*256^d ≤ b*257^d) (r : ℕ) :
    a*256^(d+r) ≤ b*257^(d+r) := by
  rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)

private theorem log_block {l j u k : ℕ} (lo : l≤j) (hi : j≤u)
    (a : 2^k*256^l ≤ 1*257^l) (b : 1*257^u < 2^(k+1)*256^u) :
    (257^j).log2=8*j+k := by
  have low := growMantissa a (j-l)
  rw [show l+(j-l)=j by omega,one_mul] at low
  have high : 257^j < 2^(k+1)*256^j := by
    by_contra! no
    have h := growMantissa (show 2^(k+1)*256^j ≤ 1*257^j by simpa using no) (u-j)
    rw [show j+(u-j)=u by omega] at h
    exact (not_le_of_gt b) h
  apply (Nat.log2_eq_iff (by positivity)).mpr
  constructor
  · rw [pow_add,pow_mul]
    simpa [mul_comm] using low
  · rw [show 8*j+k+1=8*j+(k+1) by omega,pow_add,pow_mul]
    simpa [mul_comm] using high

theorem normalize_log {j : ℕ} (hi : j≤1024) : (257^j).log2=8*j+block j := by
  unfold block
  split
  · exact log_block (l:=0) (u:=177) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  split
  · exact log_block (l:=178) (u:=355) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  split
  · exact log_block (l:=356) (u:=533) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  split
  · exact log_block (l:=534) (u:=711) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  split
  · exact log_block (l:=712) (u:=888) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  exact log_block (l:=889) (u:=1024) (by omega) (by omega) (by decide +kernel) (by decide +kernel)

#print axioms normalize_log
end JointSearch


/- Integer cross-products for screening all normalized mantissas. -/
namespace JointSearch
abbrev MassRow := JointNatScreen.Row
def asRat (z : MassRow) : ℚ×ℚ := ((z.a:ℚ)/z.b,(z.c:ℚ)/z.d)
abbrev fastPlausible := JointNatScreen.keep

private theorem rowPass {z : MassRow} {j : ℕ} (hb : 0 < z.b) (hd : 0 < z.d)
    (h : (asRat z).1 < ratio j+radius ∧ (asRat z).2 < 2/ratio j+radius) :
    let x : ℕ := 257^j
    let y : ℕ := 2^(Nat.log2 x)
    let s : ℕ := 2^36
    z.a*y*s < z.b*(x*s+y) ∧ z.c*x*s < z.d*(2*y*s+x) := by
  let x := 257^j
  let y := 2^(Nat.log2 x)
  let s : ℕ := 2^36
  have xb : (0:ℚ) < x := by dsimp [x]; positivity
  have yb : (0:ℚ) < y := by dsimp [y]; positivity
  have sb : (0:ℚ) < s := by norm_num [s]
  have bp : (0:ℚ) < z.b := by exact_mod_cast hb
  have dp : (0:ℚ) < z.d := by exact_mod_cast hd
  change (z.a:ℚ)/z.b < (x:ℚ)/y+1/s ∧ (z.c:ℚ)/z.d < 2/((x:ℚ)/y)+1/s at h
  obtain ⟨h1,h2⟩ := h
  rw [div_div_eq_mul_div] at h2
  have u := mul_lt_mul_of_pos_right ((div_lt_iff₀ bp).mp h1) (mul_pos yb sb)
  have w := mul_lt_mul_of_pos_right ((div_lt_iff₀ dp).mp h2) (mul_pos xb sb)
  have eu : (((x:ℚ)/y+1/s)*z.b)*((y:ℚ)*s) = (z.b:ℚ)*(x*s+y) := by field_simp
  have ew : ((2*(y:ℚ)/x+1/s)*z.d)*((x:ℚ)*s) = (z.d:ℚ)*(2*y*s+x) := by field_simp
  rw [eu] at u
  rw [ew] at w
  change z.a*y*s < z.b*(x*s+y) ∧ z.c*x*s < z.d*(2*y*s+x)
  exact ⟨by exact_mod_cast (show (z.a:ℚ)*y*s < (z.b:ℚ)*(x*s+y) by simpa only [mul_assoc] using u),
         by exact_mod_cast (show (z.c:ℚ)*x*s < (z.d:ℚ)*(2*y*s+x) by simpa only [mul_assoc] using w)⟩

theorem fast_of_plausible (rows : List MassRow) {j : ℕ}
    (bound : j≤1024) (pos : ∀ z∈rows, 0 < z.b ∧ 0 < z.d)
    (h : plausible (rows.map asRat) j=true) : fastPlausible rows j=true := by
  obtain ⟨p,hp,pass⟩ := List.any_eq_true.mp h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  have cr := rowPass (pos z hz).1 (pos z hz).2 (of_decide_eq_true pass)
  dsimp only at cr
  rw [normalize_log bound] at cr
  exact List.any_eq_true.mpr ⟨z,hz,decide_eq_true cr⟩

theorem finite_of_check {rows : List MassRow} {rest : List ℕ}
    (checked : (List.range 1025).all (fun n => n==0 || !(fastPlausible rows n) || rest.contains n) = true)
    {j : ℕ} (pos : 1≤j) (bounded : j≤1024) (ok : fastPlausible rows j=true) : j∈rest := by
  have pass := List.all_eq_true.mp checked j (List.mem_range.mpr (by omega))
  have nz : j≠0 := by omega
  simpa [nz,ok] using pass

#print axioms fast_of_plausible
#print axioms finite_of_check
end JointSearch


/- Exact compulsory-mass screening for the 3967 arm. -/
namespace JointSearch.Arm3967

def groups : List (List ℕ) := [[3, 5, 19, 607], [7, 223], [31, 3967]]
abbrev rows : List (ℚ×ℚ) := JointNatScreen.rows3967.map asRat
abbrev remaining : List ℕ := JointNatScreen.rem3967

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mass_rows : rowMasses groups = rows := by decide +kernel

theorem candidates {D : ℕ} (pos : 1 ≤ D) (le : D ≤ 1024) (ok : plausible rows D = true) : D∈remaining := by
  apply finite_of_check JointNatScreen.table3967 pos le
  apply fast_of_plausible _ le _ ok
  have all : JointNatScreen.rows3967.all (fun r=>decide (0 < r.b ∧ 0 < r.d)) = true := by decide +kernel
  exact fun z hz => of_decide_eq_true (List.all_eq_true.mp all z hz)

#print axioms candidates
end JointSearch.Arm3967


/- Exact compulsory-mass screening for the 4111 arm. -/
namespace JointSearch.Arm4111

def groups : List (List ℕ) := [[3, 5, 19, 607], [7, 223], [31], [4111]]
abbrev rows : List (ℚ×ℚ) := JointNatScreen.rows4111.map asRat
abbrev remaining : List ℕ := JointNatScreen.rem4111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mass_rows : rowMasses groups = rows := by decide +kernel

theorem candidates {D : ℕ} (pos : 1 ≤ D) (le : D ≤ 1024) (ok : plausible rows D = true) : D∈remaining := by
  apply finite_of_check JointNatScreen.table4111 pos le
  apply fast_of_plausible _ le _ ok
  have all : JointNatScreen.rows4111.all (fun r=>decide (0 < r.b ∧ 0 < r.d)) = true := by decide +kernel
  exact fun z hz => of_decide_eq_true (List.all_eq_true.mp all z hz)

#print axioms candidates
end JointSearch.Arm4111


/- Exact compulsory-mass screening for the 1783 arm. -/
namespace JointSearch.Arm1783

def groups : List (List ℕ) := [[3, 5, 19], [7, 223, 1783], [31, 991], [4111]]
abbrev rows : List (ℚ×ℚ) := JointNatScreen.rows1783.map asRat
abbrev remaining : List ℕ := JointNatScreen.rem1783

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mass_rows : rowMasses groups = rows := by decide +kernel

theorem candidates {D : ℕ} (pos : 1 ≤ D) (le : D ≤ 1024) (ok : plausible rows D = true) : D∈remaining := by
  apply finite_of_check JointNatScreen.table1783 pos le
  apply fast_of_plausible _ le _ ok
  have all : JointNatScreen.rows1783.all (fun r=>decide (0 < r.b ∧ 0 < r.d)) = true := by decide +kernel
  exact fun z hz => of_decide_eq_true (List.all_eq_true.mp all z hz)

#print axioms candidates
end JointSearch.Arm1783


/- A consecutive divisibility chain of compulsory labels lies on one side. -/
namespace JointSearch
open Finset

def linked : List ℕ → Bool
  | [] | [_] => true
  | a::b::cs => decide (a ∣ b+1) && linked (b::cs)

private theorem chain_mem {P T : Finset ℕ}
    (edge : ∀ p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T))
    (a : ℕ) (as : List ℕ) (chain : linked (a::as)=true)
    (mem : ∀ p∈a::as,p∈P) : ∀ p∈a::as, (p∈T ↔ a∈T) := by
  induction as generalizing a with
  | nil =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rfl
  | cons b bs ih =>
    simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at chain
    have cb := edge b (mem b (by simp)) a (mem a (by simp)) chain.1
    have tail := ih b chain.2 (fun p hp => mem p (List.mem_cons_of_mem a hp))
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · rfl
    · exact (tail p h).trans cb

theorem component_assignment {P T : Finset ℕ} {g : List ℕ} (cut : ℕ)
    (link : linked g=true) (contained : ∀ p∈g, p∈P ∧ p≤cut)
    (edge : ∀ p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) :
    ∃ s : Bool,∀ p∈g,p∈((if s then T else P\T).filter fun p=>p≤cut) := by
  cases g with
  | nil => exact ⟨false,by simp⟩
  | cons a as =>
    have same := chain_mem edge a as link (fun p hp => (contained p hp).1)
    by_cases ha : a∈T
    · exact ⟨true,fun p hp => mem_filter.mpr ⟨(same p hp).mpr ha,(contained p hp).2⟩⟩
    · exact ⟨false,fun p hp => mem_filter.mpr ⟨mem_sdiff.mpr ⟨(contained p hp).1,
        fun h => ha ((same p hp).mp h)⟩,(contained p hp).2⟩⟩

#print axioms component_assignment
end JointSearch


/- Orient the actual valuation-ten decomposition in the direction used by
the finite search. False denotes the side of mass near R. -/
namespace JointSearch
open Finset

def fibreSide (P T : Finset ℕ) (s : Bool) : Finset ℕ := if s then T else P\T

private theorem euler_eq_ratio {F : Finset ℕ} (pos : ∀p∈F,0 < p) :
    euler F = ∏p∈F, ((p:ℚ)+1)/(p:ℚ) := by
  apply prod_congr rfl
  intro p hp
  dsimp [JointClosedCut.mass]
  field_simp [show (p:ℚ)≠0 by exact_mod_cast (pos p hp).ne']

theorem orient_window {P : Finset ℕ} (h : RepeatedSource257.HasLayerTenWindow P)
    (pos : ∀p∈P,0 < p) :
    ∃ T⊆P, (∀s, Disjoint (fibreSide P T s) (fibreSide P T (!s))) ∧
      (∀s,fibreSide P T s⊆P) ∧
      (∀s p,p∈fibreSide P T s → ∀q∈P,q∣p+1 → q∈fibreSide P T s) ∧
      (∀p∈P,∀q∈P,q∣p+1 → (p∈T ↔ q∈T)) ∧
      ∃ D : ℕ, 1≤D ∧ D≤1024 ∧ ∀s : Bool,
        (if s then 2/ratio D-radius else ratio D-radius) < euler (fibreSide P T s) ∧
        euler (fibreSide P T s) < (if s then 2/ratio D+radius else ratio D+radius) := by
  obtain ⟨T,sub,edge,D,dl,du,loT,hiT,loC,hiC⟩ := h
  refine ⟨T,sub,?_,?_,?_,edge,D,dl,du,?_⟩
  · intro s
    cases s
    · exact Finset.sdiff_disjoint
    · exact Finset.disjoint_sdiff
  · intro s
    cases s <;> simp [fibreSide,sdiff_subset,sub]
  · intro s p hp q hq hd
    cases s
    · exact mem_sdiff.mpr ⟨hq,fun qT => (mem_sdiff.mp hp).2
        ((edge p (mem_sdiff.mp hp).1 q hq hd).mpr qT)⟩
    · exact (edge p (sub hp) q hq hd).mp hp
  · intro s
    have ct := euler_eq_ratio (F:=T) (fun p hp => pos p (sub hp))
    have cc := euler_eq_ratio (F:=P\T) (fun p hp => pos p (mem_sdiff.mp hp).1)
    cases s
    · simpa [fibreSide,ratio,radius,cc,Nat.cast_pow] using And.intro loC hiC
    · simpa [fibreSide,ratio,radius,ct,Nat.cast_pow] using And.intro loT hiT

#print axioms orient_window
end JointSearch


/- Transfer certified search trees to concrete closed sides of the actual
Euler product. A search pool can contain surplus labels. -/
namespace JointSearch
open Finset JointClosedCut

private theorem euler_nonneg (S : Finset ℕ) : 0 ≤ euler S :=
  prod_nonneg fun _ _ => by unfold mass; positivity

private theorem euler_mono {S U : Finset ℕ} (sub : S ⊆ U) : euler S ≤ euler U :=
  prod_le_prod_of_subset_of_one_le sub (fun _ _ => by unfold mass; positivity)
    (fun p _ _ => le_add_of_nonneg_right (by positivity))

private theorem upper_mono {T : ℕ} {cap : ℚ} {S U : Finset ℕ}
    (hT : 2 ≤ T) (hcap : 0 ≤ cap) (sub : S ⊆ U) :
    cutUpper T cap S ≤ cutUpper T cap U := by
  have unit : 1 ≤ B T := by
    have pos : (0:ℚ) < (T:ℚ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1<T by omega)
    apply (le_div_iff₀ pos).mpr
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul (euler_mono sub)
    (pow_le_pow_right₀ unit (card_le_card sub)) (pow_nonneg (by linarith) _) (euler_nonneg U)) hcap

/-- The side-cut, closure and noncollision hypotheses of the verifier follow
from the original ordinary balance and the equality of sides along edges. -/
private theorem modelWithSupport {T a e : ℕ} {cap : ℚ} {P : Finset ℕ}
    (labels : List ℕ) (kids : ℕ → Finset ℕ)
    (valid : ∀ p, ∀ q∈kids p, q.Prime ∧ q≠2 ∧ q≠257 ∧ q≤p ∧ q∣p+1)
    (hT : 2 ≤ T)
    (smooth : ∀{L : Finset ℕ}, (∀ x∈L,T<x) → (∀ x∈L,∃ k j : ℕ, 1≤k ∧ x+1=2^k*257^j) →
      (∏x∈L, B x) ≤ cap)
    (pp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (F : Bool → Finset ℕ) (all : ∀ s, F s ⊆ P)
    (disj : ∀ s, Disjoint (F s) (F (!s)))
    (closed : ∀ s p, p∈F s → ∀q∈P, q∣p+1 → q∈F s)
    (lo hi : Bool → ℚ) (window : ∀ s, lo s < euler (F s) ∧ euler (F s) < hi s) :
    ∃ W : Model (arcGraph labels kids) (eulerBounds T cap lo hi), W.X = fun s => (F s).filter (·≤T) := by
  let X := fun s => (F s).filter fun p => p≤T
  have core (q : ℕ) (pr : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts pp core bal
  have hcap : 0 ≤ cap := by
    have h := smooth (L:=∅) (by simp) (by simp)
    simpa using (zero_le_one.trans (by simpa using h : (1:ℚ) ≤ cap))
  refine ⟨ofArcs labels _ X (fun s => euler (F s)) ?_ ?_ ?_ ?_ ?_ ?_,rfl⟩
  · intro s
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (disj s)
  · intro s p hp q hq
    obtain ⟨pf,cut⟩ := mem_filter.mp hp
    obtain ⟨pr,h2,h257,hle,hd⟩ := valid p q hq
    have qp := shift q pr h2 (by simpa using h257) p (all s pf) hd
    exact mem_filter.mpr ⟨closed s p pf q qp hd,hle.trans cut⟩
  · intro s t p hp q hq c hc hd
    obtain ⟨pr,c2,cz,_,cp⟩ := valid p c hc
    exact uniq c pr c2 (by simpa using cz) p (all s (mem_filter.mp hp).1)
      q (all t (mem_filter.mp hq).1) cp (valid q c hd).2.2.2.2
  · exact window
  · intro s K sub
    exact euler_mono (sub.trans (filter_subset _ _))
  · intro s U sub
    exact (JointClosedCut.side_cut hT smooth pp bal (all s) (closed s)).trans (upper_mono hT hcap sub)


theorem reject_of_balance {T a e : ℕ} {cap : ℚ} {P : Finset ℕ}
    (pool : List ℕ) (arcs : ArcTable) (groups : List (List ℕ)) (tr : Coverage)
    (valid : ∀ p, ∀ q ∈ arcs.get p, q.Prime ∧ q≠2 ∧ q≠257 ∧ q≤p ∧ q∣p+1)
    (hT : 2 ≤ T)
    (smooth : ∀ {L : Finset ℕ}, (∀ x∈L, T < x) →
      (∀ x∈L,∃ k j : ℕ, 1≤k ∧ x+1=2^k*257^j) → (∏ x∈L, JointClosedCut.B x) ≤ cap)
    (pp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (F : Bool → Finset ℕ) (all : ∀s,F s ⊆ P)
    (disj : ∀s,Disjoint (F s) (F (!s)))
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (lo hi : Bool → ℚ) (window : ∀s, lo s < euler (F s) ∧ euler (F s) < hi s)
    (inventory : ∀p∈P,p≤T → p∈pool)
    (assigned : ∀g∈groups,∃s,∀p∈g,p∈(F s).filter (·≤T))
    (ok : cover (arcs.graph pool) (eulerBounds T cap lo hi) (emptyBox pool) groups tr=true) : False := by
  obtain ⟨W,xW⟩ := modelWithSupport pool (fun p=>(arcs.get p).toFinset)
    (fun p q h => valid p q (List.mem_toFinset.mp h)) hT smooth pp bal F all disj closed lo hi window
  apply reject W tr ok
  · rw [xW]
    intro s p hp
    exact List.mem_toFinset.mpr (inventory p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2)
  · simpa only [xW] using assigned

#print axioms reject_of_balance
end JointSearch
