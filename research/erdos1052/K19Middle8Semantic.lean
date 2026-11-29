import K19Middle8Partition
import K19Middle8Replay
import K19Mandatory1783
import JointListed1783
import JointOuterBalanceCases
import JointScreensAudit
import JointListArithmetic
import JointListSound

/-! On the 1783 branch, true side masses at a valuation-19 index force membership
in the explicit 1,095-entry shortlist at the first ordinary-prime cutoff.
The shared search has 16 placements and 571 intervals. -/
namespace K19Middle
open JointListKernel
open private JointListKernel.absent_fits JointListKernel.choose_fits JointListKernel.cluster_fits from JointListSound

private theorem high0_mono {a b : Nat} (ab : a≤b) : high false a≤high false b :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right ab _)) _
private theorem high1_anti {a b : Nat} (ab : a≤b) : high true b≤high true a :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.div_le_div_left (by omega : max 1 a ≤ max 1 b) (by omega : 0 < max 1 a)) _) _
private theorem low0_mono {a b : Nat} (ab : a≤b) : low false a≤low false b := by
  simp only [low,Bool.false_eq_true,if_false]
  exact @Nat.sub_le_sub_right (a*(ws/q)) (b*(ws/q)) (Nat.mul_le_mul_right _ ab) pad
private theorem low1_anti {a b : Nat} (ab : a≤b) : low true b≤low true a := by
  simp only [low,if_true]
  exact @Nat.sub_le_sub_right (2*q*ws/(b+extra)) (2*q*ws/(a+extra)) (Nat.div_le_div_left (Nat.add_le_add_right ab extra) (by dsimp [extra]; omega)) pad

private theorem high_not {h : Nat} {K : List Nat} (hf : highHit h K=false) :
    ¬h*(productPair K).2≤(productPair K).1*ws := by
  rcases eq : productPair K with ⟨n,d⟩
  simp only [highHit,eq] at hf
  exact of_decide_eq_false hf


private theorem stop_no {I : Input} {k a b : Nat} (W : Realization I) {x : State} (fit : Fits W x)
    (lo : ∀s,I.low s=low s k) (hi : ∀s,I.high s=high s k)
    (ak : a≤k) (kb : k≤b) (stop : stopped (measure I x) a b=true) : False := by
  simp only [stopped,Bool.or_eq_true,decide_eq_true_eq] at stop
  rcases stop with ((h|h)|h)|h
  · have fail := W.lower false _ (fit.nodup false) (fit.must false)
    rw [hi] at fail
    exact (high_not fail) (Nat.le_trans (Nat.mul_le_mul_right _ (high0_mono kb)) h)
  · have fail := W.lower true _ (fit.nodup true) (fit.must true)
    rw [hi] at fail
    exact (high_not fail) (Nat.le_trans (Nat.mul_le_mul_right _ (high1_anti ak)) h)
  · apply W.upper false _ (fit.may false)
    rw [lo]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (low0_mono ak))
  · apply W.upper true _ (fit.may true)
    rw [lo]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (low1_anti kb))

private theorem rejects_false {I : Input} {k : Nat} (W : Realization I) {x : State} (fit : Fits W x)
    (lo : ∀s,I.low s=low s k) (hi : ∀s,I.high s=high s k)
    (t : Keys) (has : t.has k=true) (ok : t.reject (measure I x)=true) : False := by
  induction t with
  | leaf a b =>
    simp only [Keys.has,Bool.and_eq_true,decide_eq_true_eq] at has
    exact stop_no W fit lo hi has.1 has.2 ok
  | node a b l r il ir =>
    simp only [Keys.has,Bool.and_eq_true,decide_eq_true_eq] at has
    simp only [Keys.reject,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with stop|⟨ll,rr⟩
    · exact stop_no W fit lo hi has.1.1 has.1.2 stop
    · split at has <;> first | exact il has.2 ll | exact ir has.2 rr

theorem verify_false {I : Input} {k : Nat} (W : Realization I)
    (lo : ∀s,I.low s=low s k) (hi : ∀s,I.high s=high s k)
    {t : Keys} (has : t.has k=true) (tr : K19Middle.Trace) {x : State} (fit : Fits W x)
    (ok : K19Middle.verify I t x tr=true) : False := by
  induction tr generalizing x with
  | close => exact rejects_false W fit lo hi t has ok
  | invalid s =>
    exact JointListKernel.verify_false W (.collision s) fit ok
  | split v a b c ia ib ic =>
    simp only [K19Middle.verify,Bool.and_eq_true] at ok
    by_cases h0 : v∈W.X false
    · exact ib (JointListKernel.choose_fits fit h0) ok.1.2
    by_cases h1 : v∈W.X true
    · exact ic (JointListKernel.choose_fits fit h1) ok.2
    exact ia (JointListKernel.absent_fits fit (fun s=>by cases s <;> assumption)) ok.1.1

theorem cover_false {I : Input} {k : Nat} (W : Realization I)
    (lo : ∀s,I.low s=low s k) (hi : ∀s,I.high s=high s k)
    {t : Keys} (has : t.has k=true) {gs : List (List Nat)}
    (assigned : ∀g∈gs,∃s,∀p∈g,p∈W.X s)
    (tr : K19Middle.Cover) {x : State} (fit : Fits W x)
    (ok : K19Middle.cover I t x gs tr=true) : False := by
  induction tr generalizing x gs with
  | terminal tr => exact verify_false W lo hi has tr fit (by simpa [K19Middle.cover] using ok)
  | fork l r il ir =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [K19Middle.cover,Bool.and_eq_true] at ok
      obtain ⟨s,h⟩ := assigned g List.mem_cons_self
      have rest := fun j (hj : j∈gs) => assigned j (List.mem_cons_of_mem g hj)
      cases s
      · exact il rest (JointListKernel.cluster_fits g fit h) ok.1
      · exact ir rest (JointListKernel.cluster_fits g fit h) ok.2

#print axioms cover_false
end K19Middle

namespace K19Middle
open JointListKernel

def atKey (I : Input) (k : Nat) : Input := {I with low := fun s=>low s k, high := fun s=>high s k}

theorem verify_at (I : Input) (k : Nat) (t : Keys) (x : State) (tr : K19Middle.Trace) :
    K19Middle.verify (atKey I k) t x tr = K19Middle.verify I t x tr := by
  induction tr generalizing x with
  | close => rfl
  | invalid => rfl
  | split v a b c ia ib ic =>
    change (_ && _ && _) = (_ && _ && _)
    rw [ia,ib,ic]
    rfl

private theorem cluster_at (I : Input) (k : Nat) (s : Bool) (x : State) (vs : List Nat) :
    cluster (atKey I k) s x vs=cluster I s x vs := by
  induction vs generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih (choose I x s p)

theorem cover_at (I : Input) (k : Nat) (t : Keys) (x : State) (groups : List (List Nat))
    (tr : K19Middle.Cover) :
    K19Middle.cover (atKey I k) t x groups tr = K19Middle.cover I t x groups tr := by
  induction tr generalizing x groups with
  | terminal tr => simpa [K19Middle.cover] using verify_at I k t x tr
  | fork l r il ir =>
    cases groups with
    | nil => rfl
    | cons g gs =>
      simp only [K19Middle.cover,cluster_at,il,ir]

end K19Middle

namespace K19Middle.Cut8
open JointListKernel

theorem retain {d : Nat} (member : d∈K19Mandatory.candidates) (w : Realization (I (key d)))
    (placed : ∀g∈groups,∃s,∀p∈g,p∈w.X s)
    (listed : ∀s,∀p∈w.X s,∃l∈pool,l.value=p) : d∈remaining := by
  rcases partition member with yes|yes
  · exfalso
    apply K19Middle.cover_false (x:=empty pool) w (fun _=>rfl) (fun _=>rfl) yes placed cert
    · exact ⟨by simp [empty],by simp [empty],listed,by simp [empty,I]⟩
    · change K19Middle.cover (atKey (I 0) (key d)) keys (empty pool) groups cert=true
      rw [cover_at]
      exact checked
  · exact yes

#print axioms retain
end K19Middle.Cut8

namespace K19Middle
open JointSearch K19Mandatory

def indexKey (d : Nat) := (atIndex d).lo/65536

private theorem widen_cells {l h k: Nat} (a : h≤l+2000000) (b : l<65536*(k+1)) :
    h≤(k+33)*65536 := by omega

set_option maxRecDepth 12000 in
theorem key_bounds {d : Nat} (dp : 0<d) (dm : d≤524288) :
    q ≤ indexKey d ∧ indexKey d≤2*q ∧
    (indexKey d:ℚ)/q≤ratio d ∧ ratio d≤((indexKey d:ℚ)+extra)/q := by
  let v := atIndex d
  have st := (output dp dm).1
  rw [←atIndex_eq dm,regular_iff] at st
  change (K19Mandatory.scale<v.lo ∧ v.hi<2*K19Mandatory.scale) ∧ v.hi≤v.lo+width at st
  have box := atIndex_bounds dp dm
  change (v.lo:ℚ)/K19Mandatory.scale ≤ ratio d ∧ ratio d ≤ (v.hi:ℚ)/K19Mandatory.scale at box
  have order : v.lo≤v.hi := by
    exact_mod_cast (div_le_div_iff_of_pos_right (by decide : (0:ℚ)<K19Mandatory.scale)).mp (box.1.trans box.2)
  let k := v.lo/65536
  have bot : k*65536≤v.lo := Nat.div_mul_le_self _ _
  have top : v.lo<65536*(k+1) := Nat.lt_mul_div_succ _ (by decide)
  have baseEq : q*65536=K19Mandatory.scale := by decide
  have hlow : q≤k := (Nat.le_div_iff_mul_le (by decide : 0<65536)).2 (by rw [baseEq]; exact st.1.1.le)
  have widthEq : 2*K19Mandatory.scale ≤ (2*q+1)*65536 := by decide
  have ktop : k≤2*q :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (((bot.trans order).trans_lt st.1.2).trans_le widthEq))
  have up : v.hi≤(k+extra)*65536 := widen_cells st.2 top
  refine ⟨hlow,ktop,?_,?_⟩
  · apply le_trans _ box.1
    change (k:ℚ)/q ≤ (v.lo:ℚ)/K19Mandatory.scale
    have hb : (k:ℚ)*65536≤v.lo := by exact_mod_cast bot
    norm_num [q,K19Mandatory.scale] <;> linarith only [hb]
  · apply box.2.trans
    change (v.hi:ℚ)/K19Mandatory.scale ≤ ((k:ℚ)+extra)/q
    have hu : (v.hi:ℚ)≤((k:ℚ)+extra)*65536 := by exact_mod_cast up
    norm_num [q,extra,K19Mandatory.scale] at hu ⊢ <;> linarith only [hu]


theorem widen {k : Nat} {r : ℚ} (kl : q≤k) (kh : k≤2*q)
    (rl : (k:ℚ)/q≤r) (ru : r≤((k:ℚ)+extra)/q) (side : Bool) :
    ((low side k:Nat):ℚ)/ws ≤ (if side then 2/r-radius else r-radius) ∧
    (if side then 2/r+radius else r+radius) ≤ ((high side k:Nat):ℚ)/ws := by
  have qp : (0:ℚ)<q := by decide
  have sp : (0:ℚ)<ws := by decide
  have kp : 0<k := lt_of_lt_of_le (by decide : 0<q) kl
  have kq : (0:ℚ)<k := by exact_mod_cast kp
  have rp : 0<r := (div_pos kq qp).trans_le rl
  have dn : 0<k+extra := by omega
  have dq : (0:ℚ)<(k:ℚ)+extra := by exact_mod_cast dn
  have ratioPad : (pad:ℚ)/ws=radius := by norm_num [pad,ws,radius]
  cases side
  · have can : pad≤k*(ws/q) := by
      have := Nat.mul_le_mul_right (ws/q) kl
      norm_num [q,ws,pad] at *; omega
    simp only [low,high,Bool.false_eq_true,if_false,Nat.cast_sub can,Nat.cast_mul,Nat.cast_add,
      sub_div,add_div,ratioPad]
    have factor : (((ws/q:Nat):ℚ)/ws)=1/q := by norm_num [q,ws]
    constructor
    · rw [mul_div_assoc,factor,mul_one_div]
      exact sub_le_sub_right rl _
    · rw [mul_div_assoc,factor,mul_one_div]
      exact add_le_add ru (le_refl radius)
  · have can : pad≤2*q*ws/(k+extra) := by
      apply (Nat.le_div_iff_mul_le dn).2
      have h := Nat.mul_le_mul_left pad (Nat.add_le_add_right kh extra)
      exact h.trans (by decide)
    have fl := Nat.div_mul_le_self (2*q*ws) (k+extra)
    have ce := Nat.lt_mul_div_succ (2*q*ws) kp
    have flQ : (((2*q*ws/(k+extra):Nat):ℚ))*((k:ℚ)+extra) ≤ 2*(q:ℚ)*ws := by exact_mod_cast fl
    have ceQ : (2:ℚ)*q*ws ≤ (k:ℚ)*(((2*q*ws/k:Nat):ℚ)+1) := by exact_mod_cast ce.le
    have inv1 : 2/(((k:ℚ)+extra)/q) ≤ 2/r :=
      div_le_div_of_nonneg_left (by decide) rp ru
    have inv2 : 2/r ≤ 2/((k:ℚ)/q) :=
      div_le_div_of_nonneg_left (by decide) (div_pos kq qp) rl
    rw [div_div_eq_mul_div] at inv1 inv2
    have l : (((2*q*ws/(k+extra):Nat):ℚ))/ws ≤ 2*q/((k:ℚ)+extra) := by
      apply (div_le_div_iff₀ sp dq).2; exact flQ
    have h : 2*(q:ℚ)/k ≤ ((((2*q*ws/k:Nat):ℚ))+1)/ws := by
      apply (div_le_div_iff₀ kq sp).2; simpa [mul_comm] using ceQ
    simp only [low,high,if_true,max_eq_right (show 1≤k by omega),Nat.cast_sub can,Nat.cast_add,Nat.cast_one,sub_div,ratioPad]
    constructor
    · exact sub_le_sub_right (l.trans inv1) _
    · rw [add_div,ratioPad]; exact add_le_add (inv2.trans h) (le_refl radius)

#print axioms widen
end K19Middle

namespace K19Middle.Cut8
open JointListKernel JointListedMask
open private JointListed1783.indexMap JointListed1783.index100000000 from JointListed1783

abbrev children := JointListed1783.children

theorem projected : pool.map Label.value=JointSearch.Arm1783.cutPool 100000000 :=
  JointListed1783.projected100000000

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem aboveOK : Rows (aboveRow pool children JointListed1783.indexMap) above=true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem clashOK : Rows (clashRow pool children JointListed1783.indexMap) clash=true := by decide +kernel

theorem above_sound {X : Finset ℕ} (listed : ∀p∈X,p∈pool.map Label.value)
    (closed : ∀p∈X,∀c∈children p,c∈X) {v : ℕ} {p : Label} (pm : p∈pool)
    (hp : p.value∈X) (hit : (above.get v).testBit p.index=true) : v∈X :=
  JointListedMask.above JointListed1783.index100000000 aboveOK listed closed pm hp hit

theorem clash_sound {X Y : Finset ℕ} (listed : ∀p∈Y,p∈pool.map Label.value)
    (closed : ∀p∈Y,∀c∈children p,c∈Y) (unique : ∀a∈X,∀b∈Y,∀c∈children a,c∈children b → a=b)
    {v : ℕ} {p : Label} (pm : p∈pool) (hv : v∈X) (hp : p.value∈Y)
    (hit : (clash.get v).testBit p.index=true) : False :=
  JointListedMask.clash JointListed1783.index100000000 clashOK listed closed unique pm hv hp hit

end K19Middle.Cut8

namespace JointSearch.ListEuler
open Finset JointListKernel
open private JointSearch.euler_mono JointSearch.upper_mono from JointSearchEuler

theorem realization_of_balance {I : Input} {a e : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (pp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s)))
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (ht : 2≤I.cutoff) (den : 0 < I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff < x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    (window : ∀s,(I.low s:ℚ)/windowscale < euler (F s) ∧ euler (F s) < (I.high s:ℚ)/windowscale)
    (above : ∀s v l,l∈I.pool → (I.above.get v).testBit l.index=true →
      l.value∈(F s).filter (·≤I.cutoff) → v∈(F s).filter (·≤I.cutoff))
    (clash : ∀s t v l,l∈I.pool → (I.clash.get v).testBit l.index=true →
      v∈(F s).filter (·≤I.cutoff) → l.value∉(F t).filter (·≤I.cutoff))
    : ∃ W : Realization I, ∀s,W.X s=(F s).filter (·≤I.cutoff) := by
  have rounding := fun U=>JointListArithmetic.cutUpper_le_upperN I.cutoff I.capN I.capD ht den U
  let X := fun s=>(F s).filter (·≤I.cutoff)
  have upper (s : Bool) (U : List Label) (contains : ∀p∈X s,∃l∈U,l.value=p) :
      euler (F s) ≤ (upperN I.cutoff (JointListKernel.bump JointListKernel.scale I.capN I.capD) U:ℚ)/JointListKernel.scale := by
    have incl : X s ⊆ (U.map Label.value).toFinset := by
      intro p hp
      obtain ⟨l,hl,eq⟩ := contains p hp
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,eq⟩)
    have cut := JointClosedCut.side_cut (a:=a) (e:=e) ht smooth pp bal (sub s) (closed s)
    exact cut.trans ((JointSearch.upper_mono ht (by positivity) incl).trans (rounding U))
  let W : Realization I :=
    { X := X
      disjoint := fun s=>Disjoint.mono (filter_subset _ _) (filter_subset _ _) (dis s)
      above := above
      clash := clash
      lower := fun s K nd contained=>JointListArithmetic.highHit_false nd ((JointSearch.euler_mono (show K.toFinset⊆F s from
        fun p hp=>(mem_filter.mp (contained p (List.mem_toFinset.mp hp))).1)).trans_lt (window s).2)
      upper := by
        intro s U contained le
        have near := (window s).1.trans_le (upper s U contained)
        have sc : (0:ℚ) < JointListKernel.scale := by norm_num [JointListKernel.scale]
        have ws : (0:ℚ) < windowscale := by norm_num [windowscale]
        have neg := (div_lt_div_iff₀ ws sc).mp near
        exact (not_le_of_gt neg) (by exact_mod_cast le) }
  exact ⟨W,fun _=>rfl⟩

#print axioms realization_of_balance
end JointSearch.ListEuler

namespace K19Middle
open Finset JointSearch JointListKernel

abbrev compulsoryLabels : Finset Nat := {3,5,19,7,223,1783,31,991,4111}

theorem middle_groups {P : Finset ℕ} {F : Bool→Finset ℕ} {t : ℕ} (ht : 4111≤t)
    (mandatory : compulsoryLabels ⊆ P) (covered : ∀p∈P,∃s,p∈F s)
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s) :
    ∀g∈K19Mandatory.groups,∃s,∀p∈g,p∈(F s).filter (·≤t) := by
  intro g hg
  simp only [K19Mandatory.groups,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · obtain ⟨s,p19⟩ := covered 19 (mandatory (by decide))
    have p5 := closed s 19 p19 5 (mandatory (by decide)) (by decide)
    have p3 := closed s 5 p5 3 (mandatory (by decide)) (by decide)
    refine ⟨s,?_⟩
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> exact mem_filter.mpr ⟨by assumption,by omega⟩
  · obtain ⟨s,p1783⟩ := covered 1783 (mandatory (by decide))
    have p223 := closed s 1783 p1783 223 (mandatory (by decide)) (by decide)
    have p7 := closed s 223 p223 7 (mandatory (by decide)) (by decide)
    refine ⟨s,?_⟩
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> exact mem_filter.mpr ⟨by assumption,by omega⟩
  · obtain ⟨s,p991⟩ := covered 991 (mandatory (by decide))
    have p31 := closed s 991 p991 31 (mandatory (by decide)) (by decide)
    refine ⟨s,?_⟩
    intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> exact mem_filter.mpr ⟨by assumption,by omega⟩
  · obtain ⟨s,p4111⟩ := covered 4111 (mandatory (by decide))
    refine ⟨s,?_⟩
    intro p hp; simp only [List.mem_singleton] at hp; subst p
    exact mem_filter.mpr ⟨p4111,ht⟩

theorem reject_key_of_balance (I : Input) (keys : Keys)
    (certified : ∃ tr,K19Middle.cover I keys (empty I.pool) K19Mandatory.groups tr=true)
    (cut : 4111≤I.cutoff) (den : 0<I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff<x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    {a e d : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (pp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : compulsoryLabels ⊆ P)
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s))) (covered : ∀p∈P,∃s,p∈F s)
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (dp : 0<d) (dm : d≤524288)
    (window : ∀s,(if s then 2/ratio d-radius else ratio d-radius)<euler (F s) ∧
      euler (F s)<(if s then 2/ratio d+radius else ratio d+radius))
    (inventory : ∀p∈P,p≤I.cutoff → ∃l∈I.pool,l.value=p)
    (ancestors : ∀s v l,l∈I.pool → (I.above.get v).testBit l.index=true →
      l.value∈(F s).filter (·≤I.cutoff) → v∈(F s).filter (·≤I.cutoff))
    (conflicts : ∀s t v l,l∈I.pool → (I.clash.get v).testBit l.index=true →
      v∈(F s).filter (·≤I.cutoff) → l.value∉(F t).filter (·≤I.cutoff)) :
    keys.has (indexKey d)≠true := by
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pp p hp).1,(pp p hp).2.1⟩
  let J := atKey I (indexKey d)
  have eb := key_bounds dp dm
  have near (s : Bool) : ((J.low s:ℕ):ℚ)/windowscale<euler (F s) ∧
      euler (F s)<((J.high s:ℕ):ℚ)/windowscale := by
    have b := widen eb.1 eb.2.1 eb.2.2.1 eb.2.2.2 s
    exact ⟨b.1.trans_lt (window s).1,(window s).2.trans_le b.2⟩
  obtain ⟨w,eq⟩ := ListEuler.realization_of_balance (I:=J) ordinary bal sub dis closed
    (show 2≤I.cutoff from (show 2≤4111 by decide).trans cut) den smooth near
    ancestors conflicts
  obtain ⟨tr,ok⟩ := certified
  have assigned : ∀g∈K19Mandatory.groups,∃s,∀p∈g,p∈w.X s := by
    intro g hg
    obtain ⟨s,h⟩ := middle_groups cut mandatory covered closed g hg
    refine ⟨s,?_⟩
    intro p hp
    rw [eq]
    exact h p hp
  have fit : JointListKernel.Fits w (empty I.pool) := by
    refine ⟨by simp [empty],by simp [empty],?_,fun _ _ hp=>hp⟩
    intro s p hp
    rw [eq] at hp
    change p∈(F s).filter (·≤I.cutoff) at hp
    exact inventory p (sub s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  intro yes
  exact K19Middle.cover_false w (fun _=>rfl) (fun _=>rfl) yes assigned tr fit
    ((cover_at I (indexKey d) keys (empty I.pool) K19Mandatory.groups tr).trans ok)

theorem reject_key_of_graph (I : Input) (keys : Keys)
    (certified : ∃ tr,K19Middle.cover I keys (empty I.pool) K19Mandatory.groups tr=true)
    (cut : 4111≤I.cutoff) (den : 0<I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff<x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    {a e d : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (pp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : compulsoryLabels ⊆ P)
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s))) (covered : ∀p∈P,∃s,p∈F s)
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (dp : 0<d) (dm : d≤524288)
    (window : ∀s,(if s then 2/ratio d-radius else ratio d-radius)<euler (F s) ∧
      euler (F s)<(if s then 2/ratio d+radius else ratio d+radius))
    (inventory : ∀p∈P,p≤I.cutoff → ∃l∈I.pool,l.value=p)
    (children : ℕ→List ℕ)
    (edge_prime : ∀p,∀q∈children p,q.Prime ∧ q≠2 ∧ q≠257 ∧ q≤p ∧ q∣p+1)
    (ancestors : ∀ {X : Finset ℕ}, (∀p∈X,p∈I.pool.map Label.value) →
      (∀p∈X,∀c∈children p,c∈X) →
      ∀ {v : ℕ} {l : Label}, l∈I.pool → l.value∈X → (I.above.get v).testBit l.index=true → v∈X)
    (conflicts : ∀ {X Y : Finset ℕ}, (∀p∈Y,p∈I.pool.map Label.value) →
      (∀p∈Y,∀c∈children p,c∈Y) →
      (∀v∈X,∀p∈Y,∀c∈children v,c∈children p → v=p) →
      ∀ {v : ℕ} {l : Label},l∈I.pool → v∈X → l.value∈Y → (I.clash.get v).testBit l.index=true → False)
    : keys.has (indexKey d)≠true := by
  let X (s : Bool) := (F s).filter (·≤I.cutoff)
  have listed (s : Bool) (p : Nat) (hp : p∈X s) : p∈I.pool.map Label.value :=
    List.mem_map.mpr (inventory p (sub s (mem_filter.mp hp).1) (mem_filter.mp hp).2)
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pp p hp).1,(pp p hp).2.1⟩
  have mark (q : ℕ) (pr : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary mark bal
  have down (s : Bool) : ∀p∈X s,∀c∈children p,c∈X s := by
    intro p hp c hc
    obtain ⟨pf,b⟩ := mem_filter.mp hp
    obtain ⟨pr,c2,c257,le,dv⟩ := edge_prime p c hc
    exact mem_filter.mpr ⟨closed s p pf c (shift c pr c2 (by simpa using c257) p (sub s pf) dv) dv,le.trans b⟩
  have unique (s t : Bool) :
      ∀v∈X s,∀p∈X t,∀c∈children v,c∈children p → v=p := by
    intro v hv p hp c cv cp
    obtain ⟨pr,c2,cz,_,hd⟩ := edge_prime v c cv
    exact uniq c pr c2 (by simpa using cz) v (sub s (mem_filter.mp hv).1)
      p (sub t (mem_filter.mp hp).1) hd (edge_prime p c cp).2.2.2.2
  exact reject_key_of_balance I keys certified cut den smooth pp bal mandatory sub dis covered closed dp dm window inventory
    (fun s v l hl hbit hp=>ancestors (listed s) (down s) hl hp hbit)
    (fun s t v l hl hit hv hp=>conflicts (listed t) (down t) (unique s t) hl hv hp hit)

#print axioms reject_key_of_balance
#print axioms reject_key_of_graph
end K19Middle

namespace K19Middle.Cut8
open Finset JointSearch JointListKernel JointOuterInventory

theorem actual_partition {a e d : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (pp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : mandatoryCore .present1783 ⊆ P)
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s))) (covered : ∀p∈P,∃s,p∈F s)
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (dp : 0<d) (dm : d≤524288)
    (window : ∀s,(if s then 2/ratio d-radius else ratio d-radius)<euler (F s) ∧
      euler (F s)<(if s then 2/ratio d+radius else ratio d+radius)) : d∈remaining := by
  have full : ∀g∈K19Mandatory.groups,∃s,∀p∈g,p∈F s := by
    intro g hg
    obtain ⟨s,h⟩ := middle_groups (t:=100000000) (by decide) mandatory covered closed g hg
    exact ⟨s,fun p hp=>(mem_filter.mp (h p hp)).1⟩
  have prior := K19Mandatory.assignment_mem dp dm full (window false).2 (window true).2
  have inventory (p : ℕ) (hp : p∈P) (small : p≤100000000) : ∃l∈pool,l.value=p := by
    apply List.mem_map.mp
    rw [projected,JointSearch.Arm1783.cutPool,JointSearch.Arm1783.pool_eq]
    exact balance_coverage .present1783 pp bal mandatory (by decide : 100000000≤(data .present1783).T) p hp small
  rcases partition prior with yes|answer
  · exact False.elim (reject_key_of_graph (I 0) keys ⟨cert,checked⟩ (by decide) (by decide)
      JointClosedCut.smooth_100000000 pp bal mandatory sub dis covered closed dp dm window inventory
      children JointSearch.Arm1783.edge_prime (fun a b=>above_sound a b) (fun a b c=>clash_sound a b c) yes)
  · exact answer

#print axioms actual_partition
end K19Middle.Cut8
