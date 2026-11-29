import K19MandatoryKernel

namespace K19Mandatory

inductive Tree where
  | leaf (ls : List Nat)
  | node (midpoint : State) (left right : Tree)

def Tree.hits : Tree → List Nat
  | .leaf ls => ls
  | .node _ l r => l.hits ++ r.hits

def Tree.valid : Nat → Tree → Nat → State → State → Bool
  | 0,.leaf ls,d,v,w => check 1024 d v ls w
  | h+1,.node m l r,d,v,w =>
    Tree.valid h l d v m && Tree.valid h r (d+1024*2^h) m w
  | _,_,_,_,_ => false

theorem iter_add (a b : Nat) (v : State) :
    iter (a+b) v = iter b (iter a v) := by
  induction a generalizing v with
  | zero => simp [iter]
  | succ a ih => simpa only [Nat.succ_add,iter] using ih (advance v)

theorem Tree.valid_sound {h d : Nat} {t : Tree} {v w : State}
    (ok : Tree.valid h t d v w=true) :
    iter (1024*2^h) v=w ∧ ∀ j, 0<j → j≤1024*2^h →
      regular (iter j v)=true ∧ (accept (iter j v).lo=true → d+j ∈ t.hits) := by
  induction h generalizing t d v w with
  | zero =>
    cases t with
    | leaf ls => simpa [Tree.hits] using check_sound ok
    | node => contradiction
  | succ h ih =>
    cases t with
    | leaf => contradiction
    | node m l r =>
      simp only [Tree.valid,Bool.and_eq_true] at ok
      obtain ⟨lh,rh⟩ := ok
      obtain ⟨le,ls⟩ := ih lh
      obtain ⟨re,rs⟩ := ih rh
      let n := 1024*2^h
      have dbl : 1024*2^(h+1)=n+n := by simp [n,Nat.pow_succ,Nat.mul_add,Nat.mul_two]
      rw [dbl]
      refine ⟨by rw [iter_add,le]; exact re,?_⟩
      intro j jp jb
      by_cases small : j≤n
      · obtain ⟨rg,ps⟩ := ls j jp small
        exact ⟨rg,fun p=>List.mem_append_left _ (ps p)⟩
      · have diff : n+(j-n)=j := by omega
        obtain ⟨rg,ps⟩ := rs (j-n) (by omega) (by omega)
        have move : iter j v=iter (j-n) m := by
          calc
            iter j v = iter (n+(j-n)) v := congrArg (fun k=>iter k v) diff.symm
            _ = iter (j-n) m := by rw [iter_add,le]
        rw [move]
        refine ⟨rg,fun p=>List.mem_append_right _ ?_⟩
        have mem := ps p
        have idx : d+1024*2^h+(j-n)=d+j := by change d+n+(j-n)=d+j; omega
        simpa only [idx] using mem

end K19Mandatory
