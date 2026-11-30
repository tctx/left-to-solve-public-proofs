import K19WeightedTerminal
import K19IndexedCollision
import K19PureInterface

/-! Evaluate a fine residual using a precomputed upper-product tree and a
certified label-index map. A root-count comparison handles the remaining
small upper-bound gaps. -/
namespace K19WeightedCoeff
open JointListKernel K19Middle K19Middle.Eager K19Middle.Bits
variable (weight : Nat → Nat)
def run (tr : K19Coefficient.Tree) (idx : IndexedCollision.Index) (I : Input) (x : Snapshot) :
    JointListKernel.Trace → Bool
 | .collision s => IndexedCollision.invalid idx x s
 | .tooLarge s => highHit (I.high s) (x.toBits.required s)
 | .tooSmall s =>
   let v := K19Coefficient.bound tr (bump scale I.capN I.capD) (x.toBits.allowed s)
   decide (v*windowscale≤I.low s*scale) ||
     K19WeightedTerminal.hit weight I (I.low s) (x.toBits.required s) (poolOf I (x.toBits.allowed s))
 | .excludeOne s v k =>
   highHit (I.high s) ((x.toBits.required s).insert v) &&
     run tr idx I (store (K19PureResidual.forbid I s x.toBits v)) k
 | .split v a b c =>
   run tr idx I (store (absentB I x.toBits v)) a &&
     run tr idx I (store (selectB I x.toBits false v)) b &&
     run tr idx I (store (selectB I x.toBits true v)) c

theorem run_sound (I : Input) (shape : K19Coefficient.Shape) (idx : IndexedCollision.Index)
    (listed : K19Coefficient.items shape=I.pool) (valid : IndexedCollision.agrees idx I.pool=true)
    (ht : 2≤I.cutoff) (den : 0<I.capD) (more : I.capD≤I.capN)
    (x : Snapshot) (k : JointListKernel.Trace)
    (ok : run weight (K19Coefficient.annotate I.cutoff shape) idx I x k=true) :
    K19WeightedTerminal.rootVerify weight I (toState I x.toBits) k=true := by
  induction k generalizing x with
  | collision s => exact IndexedCollision.invalid_sound idx valid x s ok
  | tooLarge s => exact ok
  | tooSmall s =>
    simp only [run,Bool.or_eq_true] at ok
    simp only [K19WeightedTerminal.rootVerify,Bool.or_eq_true]
    rcases ok with rough|sharp
    · apply Or.inl
      apply decide_eq_true
      have h := K19Coefficient.bound_ok I.cutoff ht shape (bump scale I.capN I.capD)
        (x.toBits.allowed s) (K19Coefficient.grows _ _ _ den more)
      rw [listed] at h
      exact Nat.le_trans (Nat.mul_le_mul_right _ h) (of_decide_eq_true rough)
    · exact Or.inr sharp
  | excludeOne s v k ih =>
    obtain ⟨h,r⟩ := Bool.and_eq_true_iff.mp ok
    have k := ih _ r
    rw [restore,K19PureResidual.forbid_eq] at k
    exact Bool.and_eq_true_iff.mpr ⟨h,k⟩
  | split p a b c ia ib ic =>
    obtain ⟨⟨ha,hb⟩,hc⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    have a := ia _ ha
    have b := ib _ hb
    have c := ic _ hc
    simp only [restore,absent_eq,select_eq] at a b c
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,c⟩

def cover (tr : K19Coefficient.Tree) (idx : IndexedCollision.Index) (I : Input) (x : Snapshot)
    (gs : List (List Nat)) : JointListKernel.Cover → Bool
 | .close k => run weight tr idx I x k
 | .next a b => match gs with
   | []=>false
   | g::rest=>cover tr idx I (store (clusterB I false x.toBits g)) rest a &&
     cover tr idx I (store (clusterB I true x.toBits g)) rest b

theorem cover_sound (I : Input) (shape : K19Coefficient.Shape) (idx : IndexedCollision.Index)
    (listed : K19Coefficient.items shape=I.pool) (valid : IndexedCollision.agrees idx I.pool=true)
    (ht : 2≤I.cutoff) (den : 0<I.capD) (more : I.capD≤I.capN)
    (x : Snapshot) (gs : List (List Nat)) (k : JointListKernel.Cover)
    (ok : cover weight (K19Coefficient.annotate I.cutoff shape) idx I x gs k=true) :
    K19WeightedTerminal.rootCover weight I (toState I x.toBits) gs k=true := by
  induction k generalizing x gs with
  | close k => simpa only [K19WeightedTerminal.rootCover] using run_sound weight I shape idx listed valid ht den more x k (by simpa only [cover] using ok)
  | next a b ia ib =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
      have a := ia _ _ ha
      have b := ib _ _ hb
      simp only [restore,cluster_eq] at a b
      exact Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem certificate (I : Input) (shape : K19Coefficient.Shape) (idx : IndexedCollision.Index)
    (listed : K19Coefficient.items shape=I.pool) (valid : IndexedCollision.agrees idx I.pool=true)
    (ht : 2≤I.cutoff) (den : 0<I.capD) (more : I.capD≤I.capN)
    (groups : List (List Nat)) (k : JointListKernel.Cover)
    (ok : cover weight (K19Coefficient.annotate I.cutoff shape) idx I (K19PureResidual.initial I.pool) groups k=true) :
    K19WeightedTerminal.rootCover weight I (empty I.pool) groups k=true := by
  have h:=cover_sound weight I shape idx listed valid ht den more _ _ _ ok
  rw [K19PureResidual.starting] at h
  exact h
#print axioms certificate
end K19WeightedCoeff
