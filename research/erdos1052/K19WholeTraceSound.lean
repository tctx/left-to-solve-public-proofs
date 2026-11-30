import K19WholeTraceKernel
import K19Middle8Semantic

namespace K19WholeTrace
open Finset JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19Middle.Fragments
open private JointListKernel.absent_fits JointListKernel.choose_fits from JointListSound

structure Total {I : Input} (W : Realization I) : Prop where
  lower : ∀K : List Nat,K.Nodup → K.toFinset⊆W.X false ∪ W.X true → highHit (2*windowscale) K≠true
  upper : ∀U : List Label,(∀v∈W.X false ∪ W.X true,∃l∈U,l.value=v) → ∀up,
    upperN I.cutoff (bump scale I.capN I.capD) U≤up → tooSmall up≠true

theorem excludes {I : Input} {ks : Keys} {k : Nat} (W : Realization I) (total : Total W)
    (lo : ∀s,I.low s=low s k) (hi : ∀s,I.high s=high s k) (has : ks.has k=true)
    (shape : K19Coefficient.Shape) (idx : IndexedCollision.Index)
    (pool : K19Coefficient.items shape=I.pool) (table : IndexedCollision.agrees idx I.pool=true)
    (ht : 2≤I.cutoff) (den : 0<I.capD) (more : I.capD≤I.capN)
    (tr : Trace) (x : Snapshot) (fit : Fits W (toState I x.toBits))
    (ok : run I ks (K19Coefficient.annotate I.cutoff shape) idx x tr=true) : False := by
  induction tr generalizing x with
  | close =>
    obtain ⟨t,h⟩ := K19Coefficient.closed I shape ks x pool ht den more ok
    exact K19Middle.verify_false W lo hi has t fit h
  | invalid b =>
    exact K19Middle.verify_false W lo hi has (.invalid b) fit (IndexedCollision.invalid_sound idx table x b ok)
  | lower =>
    have d : List.Disjoint x.must0 x.must1 := by
      intro v h0 h1
      exact Finset.disjoint_left.mp (W.disjoint false) (fit.must false v h0) (fit.must true v h1)
    apply total.lower (x.must0++x.must1)
      (List.nodup_append'.mpr ⟨fit.nodup false,fit.nodup true,d⟩) _ ok
    intro v h
    rcases List.mem_append.mp (List.mem_toFinset.mp h) with a|b
    · exact mem_union_left _ (fit.must false _ a)
    · exact mem_union_right _ (fit.must true _ b)
  | upper =>
    let base := bump scale I.capN I.capD
    have base_ok : scale≤base := K19Coefficient.grows _ _ _ den more
    have bound := K19Coefficient.bound_ok _ ht shape base (x.may0 ||| x.may1) base_ok
    rw [pool] at bound
    apply total.upper (poolOf I (x.may0 ||| x.may1)) _ _ bound ok
    intro v h
    rcases mem_union.mp h with a|b
    · exact contains x false (fit.may false v a)
    · exact contains x true (fit.may true v b)
  | split v a b c ia ib ic =>
    obtain ⟨⟨ha,hb⟩,hc⟩ := (by simpa only [run,Bool.and_eq_true] using ok : (_ ∧ _) ∧ _)
    by_cases h0 : v∈W.X false
    · apply ib _ _ hb
      simpa only [next,restore,select_eq] using JointListKernel.choose_fits fit h0
    by_cases h1 : v∈W.X true
    · apply ic _ _ hc
      simpa only [next,restore,select_eq] using JointListKernel.choose_fits fit h1
    apply ia _ _ ha
    simpa only [next,restore,absent_eq] using
      JointListKernel.absent_fits fit (fun s=>by cases s <;> assumption)

#print axioms excludes
end K19WholeTrace
