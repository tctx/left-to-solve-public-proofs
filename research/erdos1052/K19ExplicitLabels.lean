import JointListSound

/-! Removing the excluded label itself also works when its ancestor-mask row is sparse. -/
namespace K19ExplicitLabels
open JointListKernel Finset
open private JointListKernel.ban_fits JointListKernel.choose_fits JointListKernel.absent_fits from JointListSound

def remove (x : State) (rejectSide : Bool → Bool) (p : Nat) : State :=
  ⟨x.must,fun s=>(x.may s).filter fun l=>!(rejectSide s && l.value==p)⟩

theorem remove_fits {I} {W : Realization I} {x side p} (fit : Fits W x)
    (no : ∀s,side s=true → p∉W.X s) : Fits W (remove x side p) := by
  refine ⟨fit.must,fit.nodup,?_,?_⟩
  · intro s v hv
    obtain ⟨l,hl,eq⟩ := fit.may s v hv
    refine ⟨l,List.mem_filter.mpr ⟨hl,?_⟩,eq⟩
    cases h : side s with
    | false => simp [h]
    | true =>
      have ne : l.value ≠ p := by
        intro same
        apply no s h
        rwa [←same,eq]
      simp [h,ne]
  · intro s l hl
    exact fit.pool s l (List.mem_filter.mp hl).1

def forbid (I : Input) (x : State) (s : Bool) (p : Nat) :=
  remove (ban I x s p) (fun t=>t==s) p
def skipLabel (I : Input) (x : State) (p : Nat) :=
  remove (absent I x p) (fun _=>true) p
def select (I : Input) (x : State) (s : Bool) (p : Nat) :=
  remove (choose I x s p) (fun t=>t != s) p

theorem forbid_fits {I} {W : Realization I} {x s p} (fit : Fits W x) (abs : p∉W.X s) :
    Fits W (forbid I x s p) := by
  apply remove_fits (JointListKernel.ban_fits fit abs)
  intro t he; simpa [beq_iff_eq.mp he] using abs

theorem omit_fits {I} {W : Realization I} {x p} (fit : Fits W x) (abs : ∀s,p∉W.X s) :
    Fits W (skipLabel I x p) := remove_fits (JointListKernel.absent_fits fit abs) (fun s _=>abs s)

theorem select_fits {I} {W : Realization I} {x s p} (fit : Fits W x) (has : p∈W.X s) :
    Fits W (select I x s p) := by
  apply remove_fits (JointListKernel.choose_fits fit has)
  intro t diff
  have ne : t≠s := bne_iff_ne.mp diff
  have eq : t=(!s) := by cases t <;> cases s <;> simp_all
  rw [eq]
  exact Finset.disjoint_left.mp (W.disjoint s) has

def group (I : Input) (s : Bool) (x : State) (g : List Nat) := g.foldl (fun a v=>select I a s v) x
theorem group_fits {I} {W : Realization I} {x s} (g : List Nat) (fit : Fits W x)
    (all : ∀v∈g,v∈W.X s) : Fits W (group I s x g) := by
  induction g generalizing x with
  | nil => exact fit
  | cons p ps ih =>
    exact ih (select_fits fit (all p List.mem_cons_self)) (fun v hv=>all v (List.mem_cons_of_mem p hv))
#print axioms group_fits
end K19ExplicitLabels
