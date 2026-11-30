import K19Frozen11
import K19Index11
import K19WholeFragments

/-! A subset of the original key tree whose leaves are impossible for the ten remaining placements. -/
namespace Frozen11RangeFilter
open K19Middle K19Middle.Frozen11
set_option maxHeartbeats 0
set_option maxRecDepth 65000

def ratios : List (Nat × Nat × Nat × Nat) :=
  [(275951648768,138014931877,1,1),
   (134742016,77406019,2048,1783),
   (32768,18829,8421376,7329913),
   (131584,78109,2097152,1766953),
   (32,19,8623489024,7263943783),
   (2097152,1766953,131584,78109),
   (8421376,7329913,32768,18829),
   (2048,1783,134742016,77406019),
   (4210688,4074001,65536,33877),
   (1024,991,269484032,139268347)]

def pick (a b : Nat) := ratios.all fun v =>
  high false b * v.2.1 ≤ v.1 * ws || high true a * v.2.2.2 ≤ v.2.2.1 * ws

def prune (p : Nat → Nat → Bool) : Keys → Keys
  | .leaf a b => if p a b then .leaf a b else .node (b+1) b (.leaf 0 0) (.leaf 0 0)
  | .node a b l r => .node a b (prune p l) (prune p r)

theorem prune_hi (p : Nat → Nat → Bool) (t : Keys) : (prune p t).hi = t.hi := by
  cases t with
  | leaf a b => by_cases h : p a b <;> simp [prune,Keys.hi,h]
  | node => rfl

theorem contained (p : Nat → Nat → Bool) (t : Keys) (k : Nat) :
    (prune p t).has k = true → t.has k = true := by
  induction t with
  | leaf a b =>
    cases hp : p a b with
    | true => simp [prune,hp]
    | false =>
      intro hit
      have eq : prune p (.leaf a b) = .node (b+1) b (.leaf 0 0) (.leaf 0 0) := by simp [prune,hp]
      rw [eq] at hit
      have both := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1
      have h₁ : b+1 ≤ k := of_decide_eq_true both.1
      have h₂ : k ≤ b := of_decide_eq_true both.2
      omega
  | node a b l r il ir =>
    simp only [prune,Keys.has,prune_hi,Bool.and_eq_true]
    rintro ⟨bounds,hit⟩
    refine ⟨bounds,?_⟩
    by_cases go : k ≤ l.hi
    · simpa [go] using il (by simpa [go] using hit)
    · simpa [go] using ir (by simpa [go] using hit)

def countWhere (p : Nat → Nat → Bool) : Keys → Nat
  | .leaf a b => if p a b then 1 else 0
  | .node _ _ l r => countWhere p l + countWhere p r

def selected := prune pick LiteralKeys.keys11
theorem total_ranges : countWhere (fun _ _=>true) LiteralKeys.keys11 = 985 := by decide +kernel
theorem excluded_ranges : countWhere pick LiteralKeys.keys11 = 368 := by decide +kernel
theorem close0 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [false,false,false,false]) :=
  ⟨.close,by decide +kernel⟩
theorem close4 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [false,true,false,false]) :=
  ⟨.close,by decide +kernel⟩
theorem close5 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [false,true,false,true]) :=
  ⟨.close,by decide +kernel⟩
theorem close6 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [false,true,true,false]) :=
  ⟨.close,by decide +kernel⟩
theorem close7 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [false,true,true,true]) :=
  ⟨.close,by decide +kernel⟩
theorem close9 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,false,false,true]) :=
  ⟨.close,by decide +kernel⟩
theorem close10 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,false,true,false]) :=
  ⟨.close,by decide +kernel⟩
theorem close11 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,false,true,true]) :=
  ⟨.close,by decide +kernel⟩
theorem close12 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,true,false,false]) :=
  ⟨.close,by decide +kernel⟩
theorem close13 :
    K19WholeTrace.Checked I selected Coefficient.tree Indexed.table (rootState [true,true,false,true]) :=
  ⟨.close,by decide +kernel⟩

#print axioms excluded_ranges
#print axioms close0
end Frozen11RangeFilter
