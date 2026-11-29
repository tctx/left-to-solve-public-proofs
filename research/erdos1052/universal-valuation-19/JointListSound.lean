import JointListKernel
import Mathlib.Tactic

namespace JointListKernel
open Finset

/-- The two actual small supports, with the meaning of each Boolean
test in the purely integer checker. -/
structure Realization (I : Input) where
  X : Bool → Finset ℕ
  disjoint : ∀s,Disjoint (X s) (X (!s))
  above : ∀s v p,p∈I.pool → (I.above.get v).testBit p.index=true → p.value∈X s → v∈X s
  clash : ∀s t v p,p∈I.pool → (I.clash.get v).testBit p.index=true → v∈X s → p.value∉X t
  lower : ∀s K,K.Nodup → (∀p∈K,p∈X s) → highHit (I.high s) K=false
  upper : ∀s U,(∀p∈X s,∃l∈U,l.value=p) →
    ¬(upperN I.cutoff (bump scale I.capN I.capD) U*windowscale ≤ I.low s*scale)

structure Fits {I : Input} (W : Realization I) (x : State) : Prop where
  must : ∀s,∀p∈x.must s,p∈W.X s
  nodup : ∀s,(x.must s).Nodup
  may : ∀s,∀p∈W.X s,∃l∈x.may s,l.value=p
  pool : ∀s,∀l∈x.may s,l∈I.pool

private theorem pmask {i : Nat} {L : List Label} {p : Label} :
    p∈dropMask i L ↔ p∈L ∧ i.testBit p.index=false := by simp [dropMask]

private theorem ban_fits {I : Input} {W : Realization I} {s v x} (fit : Fits W x)
    (no : v∉W.X s) : Fits W (ban I x s v) := by
  refine ⟨fit.must,fit.nodup,?_,?_⟩
  · intro t p hp
    obtain ⟨l,hl,eq⟩ := fit.may t p hp
    by_cases same : t=s
    · subst t
      refine ⟨l,?_,eq⟩
      simp only [ban,if_true,pmask]
      refine ⟨hl,Bool.eq_false_iff.mpr (fun b=>no (W.above s v l (fit.pool s l hl) b (eq.symm ▸ hp)))⟩
    · exact ⟨l,by simpa [ban,same] using hl,eq⟩
  · intro t l h
    by_cases same : t=s
    · exact fit.pool t l ((pmask.mp (by simpa [ban,same] using h : l∈dropMask (I.above.get v) (x.may t))).1)
    · exact fit.pool t l (by simpa [ban,same] using h)

private theorem absent_fits {I : Input} {W : Realization I} {v x} (fit : Fits W x)
    (no : ∀s,v∉W.X s) : Fits W (absent I x v) := by
  refine ⟨fit.must,fit.nodup,?_,fun t l hl=>fit.pool t l (pmask.mp hl).1⟩
  intro s p hp
  obtain ⟨l,hl,eq⟩ := fit.may s p hp
  exact ⟨l,pmask.mpr ⟨hl,Bool.eq_false_iff.mpr (fun b=>no s (W.above s v l (fit.pool s l hl) b (eq.symm ▸ hp)))⟩,eq⟩

private theorem choose_fits {I : Input} {W : Realization I} {s v x} (fit : Fits W x)
    (has : v∈W.X s) : Fits W (choose I x s v) := by
  constructor
  · intro t p h
    by_cases st : t=s
    · subst t
      rcases List.mem_insert_iff.mp (by simpa [choose] using h : p∈(x.must s).insert v) with rfl|h
      · exact has
      · exact fit.must s p h
    · exact fit.must t p (by simpa [choose,st] using h)
  · intro t
    by_cases st : t=s
    · subst t; simpa only [choose,if_true] using ((fit.nodup s).insert (a:=v))
    · simpa [choose,st] using fit.nodup t
  · intro t p hp
    obtain ⟨l,hl,eq⟩ := fit.may t p hp
    have pl : l∈I.pool := fit.pool t l hl
    have inX : l.value∈W.X t := eq.symm ▸ hp
    have safe : l∈dropMask (I.clash.get v) (x.may t) :=
      pmask.mpr ⟨hl,Bool.eq_false_iff.mpr (fun b=>W.clash s t v l pl b has inX)⟩
    refine ⟨l,?_,eq⟩
    by_cases st : t=s
    · simpa [choose,st] using safe
    · have opp : t= !s := by cases s <;> cases t <;> simp_all
      have no : v∉W.X t := opp.symm ▸ (Finset.disjoint_left.mp (W.disjoint s) has)
      simpa only [choose,if_neg st] using pmask.mpr ⟨safe,Bool.eq_false_iff.mpr
        (fun b=>no (W.above t v l pl b inX))⟩
  · intro t l h
    by_cases st : t=s
    · exact fit.pool t l (pmask.mp (by simpa only [choose,if_pos st] using h :
        l∈dropMask (I.clash.get v) (x.may t))).1
    · exact fit.pool t l (pmask.mp (pmask.mp (by simpa only [choose,if_neg st] using h :
        l∈dropMask (I.above.get v) (dropMask (I.clash.get v) (x.may t)))).1).1

theorem verify_false {I : Input} (W : Realization I) (k : Trace) {x : State} (fit : Fits W x)
    (ok : verify I x k=true) : False := by
  induction k generalizing x with
  | collision s =>
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp ok
    obtain ⟨l,hl,eq⟩ := fit.may s p (fit.must s p hp)
    have y : (x.may s).any (fun v=>v.value==p)=true :=
      List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
    simp [y] at h
  | tooLarge s =>
    have no := W.lower s (x.must s) (fit.nodup s) (fit.must s)
    exact Bool.false_ne_true (no.symm.trans ok)
  | tooSmall s => exact W.upper s (x.may s) (fit.may s) (of_decide_eq_true ok)
  | excludeOne s v k ih =>
    simp only [verify,Bool.and_eq_true] at ok
    obtain ⟨big,rest⟩ := ok
    apply ih _ rest
    apply ban_fits fit
    intro has
    apply Bool.false_ne_true
    symm
    refine big.symm.trans (W.lower s _ (fit.nodup s).insert ?_)
    intro p h
    rcases List.mem_insert_iff.mp h with rfl|hp
    · exact has
    · exact fit.must s p hp
  | split v a b c ia ib ic =>
    simp only [verify,Bool.and_eq_true] at ok
    obtain ⟨⟨ra,rb⟩,rc⟩ := ok
    by_cases h0 : v∈W.X false
    · exact ib (choose_fits fit h0) rb
    by_cases h1 : v∈W.X true
    · exact ic (choose_fits fit h1) rc
    exact ia (absent_fits fit (fun s=>by cases s <;> assumption)) ra

private theorem cluster_fits {I : Input} {W : Realization I} {s x} (vs : List Nat)
    (fit : Fits W x) (assigned : ∀p∈vs,p∈W.X s) : Fits W (cluster I s x vs) := by
  induction vs generalizing x with
  | nil => exact fit
  | cons p ps ih =>
    exact ih (choose_fits fit (assigned p List.mem_cons_self))
      (fun q h=>assigned q (List.mem_cons_of_mem p h))

theorem cover_false {I : Input} (W : Realization I) (k : Cover) {x gs}
    (fit : Fits W x) (assigned : ∀g∈gs,∃s,∀p∈g,p∈W.X s) (ok : cover I x gs k=true) : False := by
  induction k generalizing x gs with
  | close k => exact verify_false W k fit (by simpa [cover] using ok)
  | next l r il ir =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [cover,Bool.and_eq_true] at ok
      obtain ⟨hl,hr⟩ := ok
      obtain ⟨s,h⟩ := assigned g List.mem_cons_self
      have rest := fun k (hh : k∈gs) => assigned k (List.mem_cons_of_mem g hh)
      cases s
      · exact il (cluster_fits g fit h) rest hl
      · exact ir (cluster_fits g fit h) rest hr
#print axioms cover_false
end JointListKernel
