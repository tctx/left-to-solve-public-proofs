import K19LucasInventory
namespace K19IndexedLucas

set_option maxRecDepth 12000 in
set_option maxHeartbeats 400000 in
theorem checked_first : checkChunk seed chunks.head! = true := by decide +kernel

#print axioms checked_first
end K19IndexedLucas
