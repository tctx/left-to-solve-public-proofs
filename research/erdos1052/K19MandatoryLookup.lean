import K19MandatoryData

namespace K19Mandatory

def Tree.lookup : Nat → Tree → Nat → State → State
  | h+1,.node mid l r,j,start =>
    let n := 1024*2^h
    if j≤n then l.lookup h j start else r.lookup h (j-n) mid
  | _,_,j,start => iter j start

theorem Tree.lookup_correct {h d : Nat} {t : Tree} {v w : State}
    (ok : t.valid h d v w=true) (j : Nat) (hj : j≤1024*2^h) :
    t.lookup h j v=iter j v := by
  induction h generalizing d t v w j with
  | zero => cases t <;> rfl
  | succ h ih =>
    cases t with
    | leaf => rfl
    | node m l r =>
      simp only [Tree.valid,Bool.and_eq_true] at ok
      let n := 1024*2^h
      have dbl : 1024*2^(h+1)=n+n := by simp [n,Nat.pow_succ,Nat.mul_add,Nat.mul_two]
      rw [dbl] at hj
      change (if j≤n then _ else _)=_
      split
      · next small => exact ih ok.1 j small
      · next big =>
        have size : j-n ≤ n := by omega
        rw [ih ok.2 _ size]
        have ed := (Tree.valid_sound ok.1).1
        change iter n v=m at ed
        rw [←ed,←iter_add,show n+(j-n)=j by omega]

def atIndex (d : Nat) : State := full.lookup 9 d ⟨scale,scale⟩

theorem atIndex_eq {d : Nat} (hi : d≤524288) :
    atIndex d=iter d ⟨scale,scale⟩ := Tree.lookup_correct full_ok d hi

end K19Mandatory
