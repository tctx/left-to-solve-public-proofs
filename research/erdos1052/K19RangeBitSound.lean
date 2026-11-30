import K19RangeBitKernel
namespace K19RangeBitKernel
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager

variable {mask : Nat → Nat} {I : Input}
variable (bits : ∀p,∀l∈I.pool,(mask p).testBit l.index=(l.value==p))

include bits

theorem move_eq (b : BState) (p : Nat) (s : Bool) :
    toState I (move mask I b p s).toBits = K19LabelKernel.select I (toState I b) s p := by
  simp only [move,restore,remove_eq (bits p),select_eq,K19LabelKernel.select]
theorem omit_eq (b : BState) (p : Nat) :
    toState I (omitLabel mask I b p).toBits = K19LabelKernel.skipLabel I (toState I b) p := by
  simp only [omitLabel,restore,remove_eq (bits p),absent_eq,K19LabelKernel.skipLabel]
theorem forbid_eq (b : BState) (p : Nat) (s : Bool) :
    toState I (forbid mask I b p s).toBits = K19LabelKernel.forbid I (toState I b) s p := by
  simp only [forbid,restore,remove_eq (bits p),K19PureResidual.forbid_eq,K19LabelKernel.forbid]
theorem group_eq (x : Snapshot) (s : Bool) (g : List Nat) :
    toState I (group mask I x s g).toBits = K19LabelKernel.group I s (toState I x.toBits) g := by
  induction g generalizing x with
  | nil => rfl
  | cons v vs ih =>
    change toState I (group mask I (move mask I x.toBits v s) s vs).toBits =
      K19LabelKernel.group I s (K19LabelKernel.select I (toState I x.toBits) s v) vs
    rw [ih,move_eq bits]

theorem checked {children rows tr idx} (terminal : ∀ x k,K19CoeffResidual.run tr idx I x k=true →
    K19Mixed.rootVerify I (toState I x.toBits) k=true) (t : K19SelfRangeKernel.Tree) {x g}
    (ok : check mask children rows tr idx I x g t=true) :
    K19SelfRangeKernel.check children rows (K19Mixed.rootVerify I) I (toState I x.toBits) g t=true := by
  induction t generalizing x g with
  | done k => exact terminal x k ok
  | outer => exact ok
  | clash => exact ok
  | missing => exact ok
  | forbid s p k ih =>
    obtain ⟨big,rest⟩ := Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    exact ⟨big,forbid_eq bits x.toBits p s ▸ ih rest⟩
  | split p a b c ia ib ic =>
    obtain ⟨ab,cc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ab
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨omit_eq bits x.toBits p ▸ ia aa,
      move_eq bits x.toBits p false ▸ ib bb⟩,move_eq bits x.toBits p true ▸ ic cc⟩
  | group l r il ir =>
    cases g with
    | nil => cases ok
    | cons vs gs =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨group_eq bits x false vs ▸ il a,group_eq bits x true vs ▸ ir b⟩

#print axioms checked
end K19RangeBitKernel
