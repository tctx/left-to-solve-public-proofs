import K19FrozenPrefixData
namespace K19FrozenPrefix
set_option maxRecDepth 250000
set_option maxHeartbeats 0
theorem accepted65739 : K19BitSearch.cover input65739 K19BitSearch.initial groups trace65739=true := by decide +kernel
#print axioms accepted65739
end K19FrozenPrefix
