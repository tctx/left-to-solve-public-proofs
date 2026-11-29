import K19CoefficientTree
import K19MiddleFragments
namespace K19Coefficient
open JointListKernel K19Middle K19Middle.Bits K19Middle.Eager K19Middle.Fragments

private theorem stop_down {a b : Measures} (p : a.must0=b.must0) (q : a.must1=b.must1)
    (u : a.may0≤b.may0) (v : a.may1≤b.may1) (l h : Nat)
    (yes : stopped b l h=true) : stopped a l h=true := by
  simp only [stopped,Bool.or_eq_true,decide_eq_true_eq,p,q] at yes ⊢
  rcases yes with ((w|w)|w)|w
  · exact Or.inl (Or.inl (Or.inl w))
  · exact Or.inl (Or.inl (Or.inr w))
  · exact Or.inl (Or.inr (Nat.le_trans (Nat.mul_le_mul_right _ u) w))
  · exact Or.inr (Nat.le_trans (Nat.mul_le_mul_right _ v) w)

private theorem reject_down {a b : Measures} (p : a.must0=b.must0) (q : a.must1=b.must1)
    (u : a.may0≤b.may0) (v : a.may1≤b.may1) (ks : Keys) (yes : ks.reject b=true) :
    ks.reject a=true := by
  induction ks with
  | leaf l h => exact stop_down p q u v l h yes
  | node l h x y ix iy =>
    simp only [Keys.reject,Bool.or_eq_true,Bool.and_eq_true] at yes ⊢
    exact yes.elim (fun z=>Or.inl (stop_down p q u v l h z)) (fun z=>Or.inr ⟨ix z.1,iy z.2⟩)

def bound (tree : Tree) (base m : Nat) := base*query m tree/scale

theorem bound_ok (t : Nat) (ht : 2≤t) (s : Shape) (n m : Nat) (hn : scale≤n) :
    upperN t n ((items s).filter fun l=>m.testBit l.index)≤bound (annotate t s) n m :=
  (Nat.le_div_iff_mul_le (by decide : 0<scale)).mpr ((correct t ht s m n hn).2)

def close (I : Input) (tree : Tree) (ks : Keys) (x : Snapshot) :=
  let n:=bump scale I.capN I.capD
  ks.reject ⟨productPair x.must0,productPair x.must1,bound tree n x.may0,bound tree n x.may1⟩

theorem closed (I : Input) (s : Shape) (ks : Keys) (x : Snapshot) (pool : items s=I.pool)
    (ht : 2≤I.cutoff) (pos : 0<I.capD) (more : I.capD≤I.capN)
    (ok : close I (annotate I.cutoff s) ks x=true) : Closed I ks x := by
  let base:=bump scale I.capN I.capD
  have base_ok : scale≤base := grows _ _ _ pos more
  have h0:=bound_ok _ ht s base x.may0 base_ok
  have h1:=bound_ok _ ht s base x.may1 base_ok
  rw [pool] at h0 h1
  exact ⟨.close,reject_down (a := K19Middle.measure I (toState I x.toBits)) (b := ⟨productPair x.must0,productPair x.must1, bound (annotate I.cutoff s) base x.may0,bound (annotate I.cutoff s) base x.may1⟩) rfl rfl h0 h1 ks ok⟩
#print axioms closed
end K19Coefficient
