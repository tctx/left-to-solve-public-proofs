import K19FrozenPrefixData
import K19PureInterface

/-! Check the next shallow residual on literal support using a kernel-reducible
ordered-label cache and the sparse upper-product recurrence. -/
namespace K19FrozenPrefix
set_option maxRecDepth 250000
set_option maxHeartbeats 0
private theorem cached518130 :
    K19PureResidual.passed (K19SparsePool.build 7 pool) (K19TrieValue.build pool)
      input518130 groups trace518130=true := by decide +kernel

theorem accepted518130 : K19BitSearch.cover input518130 K19BitSearch.initial groups trace518130=true := by
  rw [← K19PureResidual.passed_eq input518130 7 groups trace518130]
  exact cached518130
#print axioms accepted518130
end K19FrozenPrefix
