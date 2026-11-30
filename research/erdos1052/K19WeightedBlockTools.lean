import K19WeightedCoeff
namespace K19WeightedCoeff
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager
variable {weight : Nat → Nat} {tr : K19Coefficient.Tree} {ix : IndexedCollision.Index} {I : Input} {x : Snapshot}
theorem split_pass {v : Nat} {a b c : JointListKernel.Trace}
    (ha : run weight tr ix I (store (absentB I x.toBits v)) a=true)
    (hb : run weight tr ix I (store (selectB I x.toBits false v)) b=true)
    (hc : run weight tr ix I (store (selectB I x.toBits true v)) c=true) :
    run weight tr ix I x (.split v a b c)=true := by simp only [run,ha,hb,hc,Bool.and_self]
theorem exclude_pass {s : Bool} {v : Nat} {a : JointListKernel.Trace}
    (h : highHit (I.high s) ((x.toBits.required s).insert v)=true)
    (ha : run weight tr ix I (store (K19PureResidual.forbid I s x.toBits v)) a=true) :
    run weight tr ix I x (.excludeOne s v a)=true := by simp only [run,h,ha,Bool.and_self]
theorem cluster_pass {g : List Nat} {gs : List (List Nat)} {a b : JointListKernel.Cover}
    (ha : cover weight tr ix I (store (clusterB I false x.toBits g)) gs a=true)
    (hb : cover weight tr ix I (store (clusterB I true x.toBits g)) gs b=true) :
    cover weight tr ix I x (g::gs) (.next a b)=true := by simp only [cover,ha,hb,Bool.and_self]
end K19WeightedCoeff
