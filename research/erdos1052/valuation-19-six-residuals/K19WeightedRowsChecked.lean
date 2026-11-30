import K19MergeWeightRows
import K19WeightedExamples
namespace K19WeightedRowsChecked
open K19MergeWeightTable
theorem data78904 : (rows78904.map (fun r=>(r.q,r.lower))) = K19WeightedExamples.rows78904 := rfl
theorem data325146 : (rows325146.map (fun r=>(r.q,r.lower))) = K19WeightedExamples.rows325146 := rfl
#print axioms data78904
#print axioms data325146
#print axioms K19MergeWeightTable.ok78904
#print axioms K19MergeWeightTable.ok325146
#print axioms K19MergeWeightTable.unary
#print axioms K19MergeWeightTable.multi
end K19WeightedRowsChecked
