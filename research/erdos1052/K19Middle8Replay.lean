import K19Middle8Data
namespace K19Middle.Cut8
open K19Middle JointListKernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root0 : K19Middle.verify (I 0) keys (placed [false,false,false,false]) t108=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root1 : K19Middle.verify (I 0) keys (placed [false,false,false,true]) t313=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root2 : K19Middle.verify (I 0) keys (placed [false,false,true,false]) t465=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root3 : K19Middle.verify (I 0) keys (placed [false,false,true,true]) t663=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root4 : K19Middle.verify (I 0) keys (placed [false,true,false,false]) t756=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root5 : K19Middle.verify (I 0) keys (placed [false,true,false,true]) t858=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root6 : K19Middle.verify (I 0) keys (placed [false,true,true,false]) t972=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root7 : K19Middle.verify (I 0) keys (placed [false,true,true,true]) t1060=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root8 : K19Middle.verify (I 0) keys (placed [true,false,false,false]) t1137=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root9 : K19Middle.verify (I 0) keys (placed [true,false,false,true]) t1273=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root10 : K19Middle.verify (I 0) keys (placed [true,false,true,false]) t1618=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root11 : K19Middle.verify (I 0) keys (placed [true,false,true,true]) t1712=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root12 : K19Middle.verify (I 0) keys (placed [true,true,false,false]) t1790=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root13 : K19Middle.verify (I 0) keys (placed [true,true,false,true]) t1926=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root14 : K19Middle.verify (I 0) keys (placed [true,true,true,false]) t2119=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root15 : K19Middle.verify (I 0) keys (placed [true,true,true,true]) t2268=true := by decide +kernel
theorem checked : K19Middle.cover (I 0) keys (empty pool) groups cert=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨root0,root1⟩),(Bool.and_eq_true_iff.mpr ⟨root2,root3⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨root4,root5⟩),(Bool.and_eq_true_iff.mpr ⟨root6,root7⟩)⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨root8,root9⟩),(Bool.and_eq_true_iff.mpr ⟨root10,root11⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨root12,root13⟩),(Bool.and_eq_true_iff.mpr ⟨root14,root15⟩)⟩)⟩)⟩)
#print axioms checked
end K19Middle.Cut8
