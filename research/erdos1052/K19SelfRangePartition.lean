import K19ExplicitLabels
import K19SelfRangeKernel

namespace K19SelfRangeKernel
open JointListKernel Finset

theorem matches_range {I x s pair} {W : Realization I} (fit : Fits W x)
    (ok : matchesSide x s pair=true) : pair.1.toFinset ⊆ W.X s ∧ W.X s ⊆ pair.2.toFinset := by
  obtain ⟨forced,allowed⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro p hp
    exact fit.must s p (List.contains_iff_mem.mp (List.all_eq_true.mp forced p (by simpa using hp)))
  · intro p hp
    obtain ⟨l,hl,eq⟩ := fit.may s p hp
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp allowed l hl) with yes | other
    · simpa [eq] using (List.contains_iff_mem.mp yes)
    · exact False.elim ((Finset.disjoint_left.mp (W.disjoint s)) hp
        (eq ▸ fit.must (!s) l.value (List.contains_iff_mem.mp other)))

theorem sound (children : ℕ → List ℕ) (rows : Bool → Nat → Option (List Nat × List Nat)) (base : State → Trace → Bool) {I : Input} (W : Realization I)
    (terminal : ∀(x : State) (k : Trace), Fits W x → base x k=true → False)
    (down : ∀s p,p∈W.X s → ∀c∈children p,c∈W.X s)
    (unique : ∀s r p,p∈W.X s → ∀v∈W.X r,∀c∈children p,c∈children v → p=v)
    (outside : ∀s i pair,rows s i=some pair → pair.1.toFinset ⊆ W.X s ∧ W.X s ⊆ pair.2.toFinset → False) (t : Tree) {x gs}
    (fit : Fits W x) (assigned : ∀g∈gs,∃s,∀p∈g,p∈W.X s) (ok : check children rows base I x gs t=true) : False := by
  induction t generalizing x gs with
  | done k => exact terminal _ k fit ok
  | outer s i =>
    cases he : rows s i with
    | none => simp [check,he] at ok
    | some row => exact outside s i row he (matches_range fit (by simpa [check,he] using ok))
  | clash s p r v c =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne] at ok
    exact ok.2 (unique s r p (fit.must s p ok.1.1.1.1) v (fit.must r v ok.1.1.1.2) c ok.1.1.2 ok.1.2)
  | missing s p c =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at ok
    have hc := down s p (fit.must s p ok.1.1) c ok.1.2
    rcases ok.2 with no | other
    · obtain ⟨l,hl,e⟩ := fit.may s c hc
      have present : (x.may s).any (fun l=>l.value==c)=true := List.any_eq_true.mpr ⟨l,hl,by simp [e]⟩
      simp [present] at no
    · exact (Finset.disjoint_left.mp (W.disjoint s)) hc (fit.must (!s) c other)
  | forbid s v k ih =>
    obtain ⟨big,rest⟩ := Bool.and_eq_true_iff.mp ok
    apply ih _ assigned rest
    apply K19ExplicitLabels.forbid_fits fit
    intro hv
    apply Bool.false_ne_true
    symm
    refine big.symm.trans (W.lower s _ (fit.nodup s).insert ?_)
    intro p hp
    rcases List.mem_insert_iff.mp hp with rfl|hp
    · exact hv
    · exact fit.must s p hp
  | split v a b c ia ib ic =>
    obtain ⟨⟨ra,rb⟩,rc⟩ : (check children rows base I (K19LabelKernel.skipLabel I x v) gs a=true ∧
      check children rows base I (K19LabelKernel.select I x false v) gs b=true) ∧
      check children rows base I (K19LabelKernel.select I x true v) gs c=true := by simpa [check,Bool.and_eq_true] using ok
    by_cases h0 : v∈W.X false
    · exact ib (K19ExplicitLabels.select_fits fit h0) assigned rb
    by_cases h1 : v∈W.X true
    · exact ic (K19ExplicitLabels.select_fits fit h1) assigned rc
    exact ia (K19ExplicitLabels.omit_fits fit (fun s=>by cases s <;> assumption)) assigned ra
  | group l r il ir =>
    cases gs with
    | nil => simp [check] at ok
    | cons g gs =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨s,h⟩ := assigned g List.mem_cons_self
      have rest := fun k (hh : k∈gs) => assigned k (List.mem_cons_of_mem g hh)
      cases s
      · exact il (K19ExplicitLabels.group_fits g fit h) rest hl
      · exact ir (K19ExplicitLabels.group_fits g fit h) rest hr
#print axioms sound
end K19SelfRangeKernel
