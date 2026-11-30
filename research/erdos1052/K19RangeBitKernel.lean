import K19SelfRangeKernel
import K19CoeffResidual13

/-! Bitset transitions with explicit removal of the pivot's own label. -/
namespace K19RangeBitKernel
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager

def singletonMask (name loc : Nat → Nat) (v : Nat) : Nat :=
  let j:=loc v
  if name j=v then 2^j else 0

theorem singleton_bit {I : Input} {name loc : Nat → Nat} (p : Nat) {l : Label}
    (hl : l∈I.pool) (values : ∀a∈I.pool,name a.index=a.value)
    (indices : ∀a∈I.pool,loc a.value=a.index) :
    (singletonMask name loc p).testBit l.index=(l.value==p) := by
  by_cases eq : l.value=p
  · subst p
    simp [singletonMask,indices l hl,values l hl,Nat.testBit_two_pow]
  · by_cases h : name (loc p)=p
    · have ne : loc p≠l.index := fun same=>eq ((values l hl).symm.trans (same ▸ h))
      simp [singletonMask,h,Nat.testBit_two_pow,eq,ne,Ne.symm ne]
    · simp [singletonMask,h,eq]

def remove (m : Nat) (x : BState) (f : Bool → Bool) : BState :=
  ⟨x.required, fun s=>if f s then dropBits (x.allowed s) m else x.allowed s⟩

theorem remove_eq {I : Input} {m p : Nat} (valid : ∀l∈I.pool,m.testBit l.index=(l.value==p))
    (x : BState) (f : Bool → Bool) :
    toState I (remove m x f)=K19LabelKernel.remove (toState I x) f p := by
  unfold toState remove K19LabelKernel.remove
  congr 1
  funext s
  cases h : f s with
  | false =>
    simp [h]
    exact (List.filter_eq_self.mpr (fun _ _=>rfl)).symm
  | true =>
    simp only [h,if_true,pool_drop,dropMask,poolOf,List.filter_filter,Bool.true_and]
    apply List.filter_congr
    intro l hl
    simp only [dropBits,Nat.testBit_xor,Nat.testBit_and,valid l hl]
    cases (x.allowed s).testBit l.index <;> cases (l.value==p) <;> rfl

def move (mask : Nat → Nat) (I : Input) (x : BState) (p : Nat) (s : Bool) : Snapshot :=
  store (remove (mask p) (selectB I x s p) (fun t=>t != s))
def omitLabel (mask : Nat → Nat) (I : Input) (x : BState) (p : Nat) : Snapshot :=
  store (remove (mask p) (absentB I x p) (fun _=>true))
def forbid (mask : Nat → Nat) (I : Input) (x : BState) (p : Nat) (s : Bool) : Snapshot :=
  store (remove (mask p) (K19PureResidual.forbid I s x p) (fun t=>t==s))
def group (mask : Nat → Nat) (I : Input) (x : Snapshot) (s : Bool) (g : List Nat) : Snapshot :=
  g.foldl (fun st p=>move mask I st.toBits p s) x

def check (mask : Nat → Nat) (children : Nat → List Nat) (rows : Bool → Nat → Option (List Nat × List Nat))
    (tr : K19Coefficient.Tree) (idx : IndexedCollision.Index) (I : Input) (x : Snapshot) (groups : List (List Nat)) :
    K19SelfRangeKernel.Tree → Bool
  | .done k => K19CoeffResidual.run tr idx I x k
  | .outer s i => ((rows s i).map (K19SelfRangeKernel.matchesSide (toState I x.toBits) s)).getD false
  | .clash s p r v c => (x.toBits.required s).contains p && (x.toBits.required r).contains v &&
      (children p).contains c && (children v).contains c && p != v
  | .missing s p c => (x.toBits.required s).contains p && (children p).contains c &&
      (!(poolOf I (x.toBits.allowed s)).any (fun l=>l.value==c) || (x.toBits.required (!s)).contains c)
  | .forbid s p k => highHit (I.high s) ((x.toBits.required s).insert p) &&
      check mask children rows tr idx I (forbid mask I x.toBits p s) groups k
  | .split p a b c =>
      check mask children rows tr idx I (omitLabel mask I x.toBits p) groups a &&
      check mask children rows tr idx I (move mask I x.toBits p false) groups b &&
      check mask children rows tr idx I (move mask I x.toBits p true) groups c
  | .group l r => match groups with
    | [] => false
    | g::rest => check mask children rows tr idx I (group mask I x false g) rest l &&
      check mask children rows tr idx I (group mask I x true g) rest r
#print axioms remove_eq
end K19RangeBitKernel
