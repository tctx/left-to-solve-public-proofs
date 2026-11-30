import K19CoeffResidual13
namespace K19CoeffShallow
open JointListKernel K19FrozenPrefix
set_option maxRecDepth 250000
set_option maxHeartbeats 0
private theorem numerical312069 :
    K19CoeffResidual13.check input312069 groups trace312069=true := by decide +kernel
#print axioms numerical312069

theorem accepted312069 :
    K19BitSearch.cover input312069 K19BitSearch.initial groups trace312069=true :=
  K19CoeffResidual13.checked _ rfl rfl (by decide) (by decide) _ _ numerical312069
#print axioms accepted312069
end K19CoeffShallow
