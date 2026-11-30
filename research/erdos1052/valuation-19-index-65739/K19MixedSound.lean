import K19Mixed
import RootCardHit
import JointListEulerLink
/-! Both integer upper bounds apply to ordinary prime sides of a unitary-perfect balance. -/
namespace K19Mixed
open JointListKernel Finset
open private JointListKernel.ban_fits JointListKernel.choose_fits JointListKernel.absent_fits JointListKernel.cluster_fits from JointListSound
theorem rootVerify_false {I : Input} (W : Realization I) (rootSound : ∀s K U, (∀p∈K,p∈W.X s) → (∀p∈W.X s,∃l∈U,l.value=p) →
        JointListKernel.rootLowHit I (I.low s) K U=false) (k : Trace) {x : State} (fit : Fits W x)
    (ok : K19Mixed.rootVerify I x k=true) : False := by
  induction k generalizing x with
  | collision s =>
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp ok
    obtain ⟨l,hl,eq⟩ := fit.may s p (fit.must s p hp)
    have y : (x.may s).any (fun v=>v.value==p)=true :=
      List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
    simp [y] at h
  | tooLarge s =>
    have no := W.lower s (x.must s) (fit.nodup s) (fit.must s)
    exact Bool.false_ne_true (no.symm.trans ok)
  | tooSmall s =>
    simp only [K19Mixed.rootVerify,Bool.or_eq_true] at ok
    rcases ok with basic | sharp
    · exact W.upper s (x.may s) (fit.may s) (of_decide_eq_true basic)
    · exact Bool.false_ne_true ((rootSound s _ _ (fit.must s) (fit.may s)).symm.trans sharp)
  | excludeOne s v k ih =>
    simp only [K19Mixed.rootVerify,Bool.and_eq_true] at ok
    obtain ⟨big,rest⟩ := ok
    apply ih _ rest
    apply JointListKernel.ban_fits fit
    intro has
    apply Bool.false_ne_true
    symm
    refine big.symm.trans (W.lower s _ (fit.nodup s).insert ?_)
    intro p h
    rcases List.mem_insert_iff.mp h with rfl|hp
    · exact has
    · exact fit.must s p hp
  | split v a b c ia ib ic =>
    simp only [K19Mixed.rootVerify,Bool.and_eq_true] at ok
    obtain ⟨⟨ra,rb⟩,rc⟩ := ok
    by_cases h0 : v∈W.X false
    · exact ib (JointListKernel.choose_fits fit h0) rb
    by_cases h1 : v∈W.X true
    · exact ic (JointListKernel.choose_fits fit h1) rc
    exact ia (JointListKernel.absent_fits fit (fun s=>by cases s <;> assumption)) ra

theorem rootCover_false {I : Input} (W : Realization I) (rootSound : ∀s K U, (∀p∈K,p∈W.X s) → (∀p∈W.X s,∃l∈U,l.value=p) →
        JointListKernel.rootLowHit I (I.low s) K U=false) (k : Cover) {x gs}
    (fit : Fits W x) (assigned : ∀g∈gs,∃s,∀p∈g,p∈W.X s) (ok : K19Mixed.rootCover I x gs k=true) : False := by
  induction k generalizing x gs with
  | close k => exact rootVerify_false W rootSound k fit (by simpa [K19Mixed.rootCover] using ok)
  | next l r il ir =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [K19Mixed.rootCover,Bool.and_eq_true] at ok
      obtain ⟨hl,hr⟩ := ok
      obtain ⟨s,h⟩ := assigned g List.mem_cons_self
      have rest := fun k (hh : k∈gs) => assigned k (List.mem_cons_of_mem g hh)
      cases s
      · exact il (JointListKernel.cluster_fits g fit h) rest hl
      · exact ir (JointListKernel.cluster_fits g fit h) rest hr
end K19Mixed
namespace JointSearch.ListEuler
open Finset JointListKernel
open private JointSearch.euler_mono JointSearch.upper_mono from JointSearchEuler

theorem mixedReject {I : Input} {a e : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (pp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s)))
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (ht : 2≤I.cutoff) (den : 0 < I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff < x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    (window : ∀s,(I.low s:ℚ)/windowscale < euler (F s) ∧ euler (F s) < (I.high s:ℚ)/windowscale)
    (groups : List (List ℕ)) (tree : Cover) (ok : K19Mixed.rootCover I (empty I.pool) groups tree=true)
    (assigned : ∀g∈groups,∃s,∀p∈g,p∈(F s).filter (·≤I.cutoff))
    (inventory : ∀p∈P,p≤I.cutoff → ∃l∈I.pool,l.value=p)
    (above : ∀s v l,l∈I.pool → (I.above.get v).testBit l.index=true →
      l.value∈(F s).filter (·≤I.cutoff) → v∈(F s).filter (·≤I.cutoff))
    (clash : ∀s t v l,l∈I.pool → (I.clash.get v).testBit l.index=true →
      v∈(F s).filter (·≤I.cutoff) → l.value∉(F t).filter (·≤I.cutoff))
    (high : ∀ {h : ℕ} {K : List ℕ},K.Nodup → euler K.toFinset < (h:ℚ)/windowscale → highHit h K=false)
    (rounding : ∀U : List Label, cutUpper I.cutoff ((I.capN:ℚ)/I.capD) (U.map Label.value).toFinset ≤
      (upperN I.cutoff (JointListKernel.bump JointListKernel.scale I.capN I.capD) U:ℚ)/JointListKernel.scale) : False := by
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
      lower := fun s K nd contained=>high nd ((JointSearch.euler_mono (show K.toFinset⊆F s from
        fun p hp=>(mem_filter.mp (contained p (List.mem_toFinset.mp hp))).1)).trans_lt (window s).2)
      upper := by
        intro s U contained le
        have near := (window s).1.trans_le (upper s U contained)
        have sc : (0:ℚ) < JointListKernel.scale := by norm_num [JointListKernel.scale]
        have ws : (0:ℚ) < windowscale := by norm_num [windowscale]
        have neg := (div_lt_div_iff₀ ws sc).mp near
        exact (not_le_of_gt neg) (by exact_mod_cast le) }
  have exactRoots : ∀s K U, (∀p∈K,p∈W.X s) → (∀p∈W.X s,∃l∈U,l.value=p) →
        rootLowHit I (I.low s) K U=false :=
    fun s K U mk mu => rootLowHit_false ht den smooth pp bal (sub s) (closed s) K U mk mu (window s).1
  apply K19Mixed.rootCover_false W exactRoots tree _ assigned ok
  constructor
  · simp [empty]
  · simp [empty]
  · intro s p hp
    obtain ⟨pf,b⟩ := mem_filter.mp (show p∈X s from hp)
    exact inventory p (sub s pf) b
  · simp [empty]

#print axioms mixedReject
end JointSearch.ListEuler
