import JointListed1783
import K19TwoCut235566Blocks
import K19TwoCut264910Blocks
import K19TwoCut237183Blocks
import K19TwoCut311705Blocks
import K19TwoCut433777Blocks

namespace K19FiveFullChecks
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem edges : ∀p,∀q∈K19RangeChildData.children p,q∈JointListed1783.children p := by
  apply K19SelfRangeKernel.table_sound K19RangeChildData.rows
  decide +kernel
#print axioms edges
end K19FiveFullChecks
namespace K19TwoCut235566
open JointListKernel
theorem accepted : K19SelfRangeKernel.check JointListed1783.children (K19RangeRows.fetch table) (K19Mixed.rootVerify input) input (empty input.pool) K19FrozenPrefix.groups tree=true :=
  K19SelfRangeKernel.lift_children K19FiveFullChecks.edges tree checkedSparse
#print axioms accepted
end K19TwoCut235566
namespace K19TwoCut264910
open JointListKernel
theorem accepted : K19SelfRangeKernel.check JointListed1783.children (K19RangeRows.fetch table) (K19Mixed.rootVerify input) input (empty input.pool) K19FrozenPrefix.groups tree=true :=
  K19SelfRangeKernel.lift_children K19FiveFullChecks.edges tree checkedSparse
#print axioms accepted
end K19TwoCut264910
namespace K19TwoCut237183
open JointListKernel
theorem accepted : K19SelfRangeKernel.check JointListed1783.children (K19RangeRows.fetch table) (K19Mixed.rootVerify input) input (empty input.pool) K19FrozenPrefix.groups tree=true :=
  K19SelfRangeKernel.lift_children K19FiveFullChecks.edges tree checkedSparse
#print axioms accepted
end K19TwoCut237183
namespace K19TwoCut311705
open JointListKernel
theorem accepted : K19SelfRangeKernel.check JointListed1783.children (K19RangeRows.fetch table) (K19Mixed.rootVerify input) input (empty input.pool) K19FrozenPrefix.groups tree=true :=
  K19SelfRangeKernel.lift_children K19FiveFullChecks.edges tree checkedSparse
#print axioms accepted
end K19TwoCut311705
namespace K19TwoCut433777
open JointListKernel
theorem accepted : K19SelfRangeKernel.check JointListed1783.children (K19RangeRows.fetch table) (K19Mixed.rootVerify input) input (empty input.pool) K19FrozenPrefix.groups tree=true :=
  K19SelfRangeKernel.lift_children K19FiveFullChecks.edges tree checkedSparse
#print axioms accepted
end K19TwoCut433777
