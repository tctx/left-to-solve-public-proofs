import K19MiddleFragments
namespace K19Middle.Fragments
open JointListKernel Bits Shape Eager

def Placements (I : Input) (ks : Keys) : List (List Nat)→Snapshot→Prop
  | [],x => Closed I ks x
  | g::gs,x =>
    Placements I ks gs (store (clusterB I false x.toBits g)) ∧
    Placements I ks gs (store (clusterB I true x.toBits g))

theorem join (I : Input) (ks : Keys) (gs : List (List Nat)) (x : Snapshot)
    (done_ : Placements I ks gs x) :
    ∃c,K19Middle.cover I ks (toState I x.toBits) gs c=true := by
  induction gs generalizing x with
  | nil =>
    obtain ⟨tr,h⟩ := done_
    exact ⟨.terminal tr,h⟩
  | cons g gs ih =>
    obtain ⟨l,hl⟩ := ih _ done_.1
    obtain ⟨r,hr⟩ := ih _ done_.2
    rw [restore,cluster_eq] at hl hr
    exact ⟨.fork l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

theorem certificate (I : Input) (ks : Keys) (gs : List (List Nat))
    (h : Placements I ks gs (store (initial I))) :
    ∃c,K19Middle.cover I ks (empty I.pool) gs c=true := by
  simpa only [restore,initial_eq] using join I ks gs _ h
#print axioms certificate
end K19Middle.Fragments
