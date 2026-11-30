import K19SelfRangeKernel
open JointListKernel
namespace K19SelfRangeKernel

def childTable : List (Nat × List Nat) → Nat → List Nat
  | [],_=>[]
  | (v,cs)::rows,p=>if p=v then cs else childTable rows p

theorem table_sound {full : Nat → List Nat} (table : List (Nat × List Nat))
    (valid : table.all (fun entry=>entry.2.all (full entry.1).contains)=true) :
    ∀p,∀q∈childTable table p,q∈full p := by
  induction table with
  | nil => simp [childTable]
  | cons row rows ih =>
    obtain ⟨v,cs⟩ := row
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp valid
    intro p q member
    by_cases eq : p=v
    · subst p
      exact List.contains_iff_mem.mp (List.all_eq_true.mp yes q (by simpa [childTable] using member))
    · exact ih more p q (by simpa [childTable,eq] using member)

theorem lift_children {core full : Nat → List Nat} (sub : ∀p,∀q∈core p,q∈full p)
    {rows terminal I} (tree : Tree) {x gs} (ok : check core rows terminal I x gs tree=true) :
    check full rows terminal I x gs tree=true := by
  induction tree generalizing x gs with
  | done => exact ok
  | outer => exact ok
  | clash s p r v c =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem] at ok ⊢
    exact ⟨⟨⟨⟨ok.1.1.1.1,ok.1.1.1.2⟩,sub p c ok.1.1.2⟩,sub v c ok.1.2⟩,ok.2⟩
  | missing s p c =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem] at ok ⊢
    exact ⟨⟨ok.1.1,sub p c ok.1.2⟩,ok.2⟩
  | forbid s p k ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨a,ih b⟩
  | split p a b c ia ib ic =>
    obtain ⟨ab,cc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ab
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ia aa,ib bb⟩,ic cc⟩
  | group l r il ir =>
    cases gs with
    | nil=>cases ok
    | cons g gs=>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨il a,ir b⟩
#print axioms lift_children
end K19SelfRangeKernel
