import JointScreensAudit
import JointListSound

/-! Transfer the integer certificate to a closed pair of sides in the
unitary Euler balance. The prime mask hypotheses are only needed for
labels in the finite inventory. -/
namespace JointSearch.ListEuler
open Finset JointListKernel
open private JointSearch.euler_mono JointSearch.upper_mono from JointSearchEuler

theorem reject {I : Input} {a e : ℕ} {P : Finset ℕ} {F : Bool→Finset ℕ}
    (pp : ∀p∈P,p.Prime ∧ p≠2)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (sub : ∀s,F s⊆P) (dis : ∀s,Disjoint (F s) (F (!s)))
    (closed : ∀s p,p∈F s → ∀q∈P,q∣p+1 → q∈F s)
    (ht : 2≤I.cutoff) (den : 0 < I.capD)
    (smooth : ∀{L : Finset ℕ}, (∀x∈L,I.cutoff < x) →
      (∀x∈L,∃k j:ℕ,1≤k ∧ x+1=2^k*257^j) → (∏x∈L,JointClosedCut.B x)≤(I.capN:ℚ)/I.capD)
    (window : ∀s,(I.low s:ℚ)/windowscale < euler (F s) ∧ euler (F s) < (I.high s:ℚ)/windowscale)
    (groups : List (List ℕ)) (tree : Cover) (ok : JointListKernel.cover I (empty I.pool) groups tree=true)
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
  apply cover_false W tree _ assigned ok
  constructor
  · simp [empty]
  · simp [empty]
  · intro s p hp
    obtain ⟨pf,b⟩ := mem_filter.mp (show p∈X s from hp)
    exact inventory p (sub s pf) b
  · simp [empty]

#print axioms reject
end JointSearch.ListEuler
