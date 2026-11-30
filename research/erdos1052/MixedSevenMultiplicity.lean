import MixedSevenExact

/-! Fix a radical and vary one prime exponent. For a prime in one of the
two primitive classes modulo seven, at most one of six consecutive positive
multiplicities can evade the mod-29 obstruction. -/
namespace MixedSevenMultiplicity
open MixedSevenExact
open MixedCyclotomicSignature (Chain)


private def pwr (r : Fin 7) : Nat→Fin 7
  | 0 => 1
  | j+1 => pwr r j*r

private def hits (a r c : Fin 7) :=
  ((List.finRange 6).filter (fun i=>a*pwr r i.val==c)).length

private theorem bound : ∀a r c : Fin 7,a≠0 → (r=3 ∨ r=5) → hits a r c≤1 := by decide +kernel

private theorem i7_pow (q j : Nat) : i7 (q^j)=pwr (i7 q) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.pow_succ,pwr]
    exact (Fin.ext (Nat.mul_mod _ _ _) : i7 (q^j*q)=i7 (q^j)*i7 q).trans
      (congrArg (fun v=>v*i7 q) ih)

theorem six {qs F a q} (ch : Chain qs F) (ok : ∀p∈qs,allowed (i7 p))
    (unit : i7 a≠0) (gen : i7 q=3 ∨ i7 q=5) :
    ((List.finRange 6).filter (fun i=>i29 (F (a*q^i.val))==1)).length≤1 := by
  let s := state qs
  have qnz : i7 q≠0 := by rcases gen with h|h <;> rw [h] <;> decide
  have product : ∀x y : Fin 7,x≠0 → y≠0 → x*y≠0 := by decide +kernel
  have nonzero (ls : List Nat) (yes : ∀p∈ls,allowed (i7 p)) : (state ls).u≠0 := by
    induction ls with
    | nil => exact (by decide : (1:Fin 7)≠0)
    | cons x xs ih =>
      have rem := ih (fun p h=>yes p (List.mem_cons_of_mem x h))
      have mov := yes x (List.mem_cons_self ..)
      exact (by decide +kernel : ∀a r : Fin 7,a≠0 → allowed r → (step ⟨0,0,a,false⟩ r).u≠0)
        (state xs).u (i7 x) rem mov
  have snz : s.u≠0 := nonzero qs ok
  have phase (i : Fin 6) : i7 (a*q^i.val)=i7 a*pwr (i7 q) i.val := by
    rw [←i7_pow]
    exact Fin.ext (Nat.mul_mod _ _ _)
  have classif (i : Fin 6) : i29 (F (a*q^i.val))=1 ↔
      (3*s.m+s.n=4 ∧ (i7 a*s.u)*pwr (i7 q) i.val=exceptionalAt s.m) := by
    have power : pwr (i7 q) i.val≠0 :=
      (by decide +kernel : ∀r : Fin 7,∀i : Fin 6,r≠0 → pwr r i.val≠0) _ i qnz
    have H := exact_exception (a:=a*q^i.val) ch ok (by rw [phase i]; exact product _ _ unit power)
    rw [phase i] at H
    have swap : ∀a b c : Fin 7,(a*b)*c=(a*c)*b := by decide +kernel
    simpa only [s,swap (i7 a) (pwr (i7 q) i.val) (state qs).u] using H
  by_cases h : 3*s.m+s.n=4
  · have same (i : Fin 6) : (i29 (F (a*q^i.val))==1)=((i7 a*s.u)*pwr (i7 q) i.val==exceptionalAt s.m) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [beq_iff_eq,h,true_and] using classif i
    simpa only [same,hits] using bound (i7 a*s.u) (i7 q) (exceptionalAt s.m) (product _ _ unit snz) gen
  · have same (i : Fin 6) : (i29 (F (a*q^i.val))==1)=false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ((classif i).mp (beq_iff_eq.mp yes)).1
    simpa only [same] using (by decide : ((List.finRange 6).filter (fun _=>false)).length≤1)

private theorem count_bound (test : Nat→Bool)
    (blocks : ∀b,((List.range 6).filter (fun j=>test (b+j))).length≤1) (n : Nat) :
    ((List.range n).filter test).length≤(n+5)/6 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases zero : n=0
    · subst n; simp
    by_cases short : n≤6
    · have sub := (List.range_sublist.mpr short).filter test
      have low := sub.length_le
      have one := blocks 0
      simp only [Nat.zero_add] at one
      change ((List.range 6).filter test).length≤1 at one
      omega
    · have lower := ih (n-6) (by omega)
      have one := blocks (n-6)
      have pieces : List.range n=List.range (n-6) ++ (List.range 6).map (n-6+·) := by
        calc
          List.range n=List.range ((n-6)+6) := congrArg List.range (by omega)
          _=_ := List.range_add
      rw [pieces,List.filter_append,List.length_append,List.filter_map,List.length_map]
      simp only [Function.comp_def] at *
      omega

/-- An arbitrary initial interval of positive multiplicities has at most its
length divided by six, rounded upwards, exceptional indices. -/
theorem interval {qs F a q} (ch : Chain qs F) (ok : ∀p∈qs,allowed (i7 p))
    (unit : i7 a≠0) (gen : i7 q=3 ∨ i7 q=5) (n : Nat) :
    ((List.range n).filter (fun i=>i29 (F (a*q^i))==1)).length≤(n+5)/6 := by
  apply count_bound
  intro b
  have pwrNZ (j : Nat) : pwr (i7 q) j≠0 := by
    induction j with
    | zero => exact (by decide : (1:Fin 7)≠0)
    | succ j ih =>
      have nz : i7 q≠0 := by rcases gen with h|h <;> rw [h] <;> decide
      exact (by decide +kernel : ∀x y : Fin 7,x≠0 → y≠0 → x*y≠0) _ _ ih nz
  have phase : i7 (a*q^b)=i7 a*pwr (i7 q) b := by rw [←i7_pow]; exact Fin.ext (Nat.mul_mod _ _ _)
  have un : i7 (a*q^b)≠0 := by rw [phase]; exact (by decide +kernel : ∀x y : Fin 7,x≠0 → y≠0 → x*y≠0) _ _ unit (pwrNZ b)
  have h := six ch ok un gen
  have listNat : List.range 6=(List.finRange 6).map Fin.val := by decide
  rw [listNat,List.filter_map,List.length_map]
  simpa only [Function.comp_def,Nat.pow_add,Nat.mul_assoc] using h

#print axioms interval
#print axioms six
end MixedSevenMultiplicity
