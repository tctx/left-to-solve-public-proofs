import Mathlib.Tactic

namespace JointSearch
open Finset

/-- Membership in either true side forces membership of every ordinary child
on that side. Two distinct suppliers of one ordinary child are incompatible. -/
structure Graph where
  /-- All labels whose presence on a side would force the argument there. -/
  above : ℕ → Finset ℕ
  /-- Labels incompatible with the argument on either side. -/
  conflict : ℕ → Finset ℕ

structure Box where
  must : Bool → Finset ℕ
  may : Bool → Finset ℕ

structure Bounds where
  low : Bool → ℚ
  high : Bool → ℚ
  /-- A lower bound for the Euler mass of the compulsory labels. -/
  lower : Finset ℕ → ℚ
  /-- An upper bound from the pool of possible labels and the outer cutoff. -/
  upper : Finset ℕ → ℚ

/-- A realization of the public certificate data. The full mass may include
labels beyond the cutoff, whilst X records only its true small support. -/
structure Model (G : Graph) (B : Bounds) where
  X : Bool → Finset ℕ
  full : Bool → ℚ
  distinct : ∀ s, Disjoint (X s) (X (!s))
  above_ok : ∀ s v p, p ∈ G.above v → p ∈ X s → v ∈ X s
  clash_ok : ∀ s t v p, v ∈ X s → p ∈ G.conflict v → p ∉ X t
  intervals : ∀ s, B.low s < full s ∧ full s < B.high s
  lower_ok : ∀ s K, K ⊆ X s → B.lower K ≤ full s
  upper_ok : ∀ s U, X s ⊆ U → full s ≤ B.upper U

def Fits (X : Bool → Finset ℕ) (Q : Box) : Prop :=
  ∀ s, Q.must s ⊆ X s ∧ X s ⊆ Q.may s

/-- Exclude the candidate and all of its ancestors on a single side. -/
def ban (G : Graph) (Q : Box) (s : Bool) (v : ℕ) : Box :=
  ⟨Q.must, fun t => if t = s then Q.may t \ G.above v else Q.may t⟩

/-- An absent candidate has no ancestor on either side. -/
def absent (G : Graph) (Q : Box) (v : ℕ) : Box :=
  ⟨Q.must, fun s => Q.may s \ G.above v⟩

/-- Selecting v forbids incompatible suppliers on both sides, and its
ancestors on the opposite side. -/
def select (G : Graph) (Q : Box) (s : Bool) (v : ℕ) : Box :=
  ⟨fun t => if t = s then insert v (Q.must t) else Q.must t,
   fun t => if t = s then Q.may t \ G.conflict v
                       else (Q.may t \ G.conflict v) \ G.above v⟩

private theorem no_above {G B} (W : Model G B) {s v p} (no : v ∉ W.X s)
    (hp : p ∈ W.X s) : p ∉ G.above v := fun h => no (W.above_ok s v p h hp)

theorem ban_sound {G B} (W : Model G B) {Q s v} (fit : Fits W.X Q)
    (no : v ∉ W.X s) : Fits W.X (ban G Q s v) := by
  intro t
  refine ⟨(fit t).1,?_⟩
  intro p hp
  by_cases ht : t = s
  · subst t
    simpa [ban] using (show p ∈ Q.may s \ G.above v from mem_sdiff.mpr ⟨(fit s).2 hp,no_above W no hp⟩)
  · simpa [ban,ht] using (fit t).2 hp

theorem absent_sound {G B} (W : Model G B) {Q v} (fit : Fits W.X Q)
    (no : ∀ s, v ∉ W.X s) : Fits W.X (absent G Q v) := by
  intro s
  exact ⟨(fit s).1,fun _ hp => mem_sdiff.mpr ⟨(fit s).2 hp,no_above W (no s) hp⟩⟩

theorem select_sound {G B} (W : Model G B) {Q v s} (fit : Fits W.X Q)
    (hv : v ∈ W.X s) : Fits W.X (select G Q s v) := by
  intro t
  by_cases ht : t = s
  · subst t
    simp only [select,if_true]
    exact ⟨insert_subset hv (fit s).1,
      fun p hp => mem_sdiff.mpr ⟨(fit s).2 hp,fun h => W.clash_ok s s v p hv h hp⟩⟩
  · have opp : t = !s := by cases s <;> cases t <;> simp_all
    have no : v ∉ W.X t := by
      rw [opp]
      exact disjoint_left.mp (W.distinct s) hv
    simp only [select,if_neg ht]
    exact ⟨(fit t).1,fun p hp => mem_sdiff.mpr ⟨
      mem_sdiff.mpr ⟨(fit t).2 hp,fun h => W.clash_ok s t v p hv h hp⟩,
      no_above W no hp⟩⟩

inductive Trace where
  | collision (side : Bool)
  | tooLarge (side : Bool)
  | tooSmall (side : Bool)
  | excludeOne (side : Bool) (v : ℕ) (rest : Trace)
  | split (v : ℕ) (none left right : Trace)
deriving Repr

/-- The certificate chooses the operation; Lean checks all numeric witnesses
and checks all three continuations of every split. -/
def verify (G : Graph) (B : Bounds) (Q : Box) : Trace → Bool
  | .collision s => decide (¬ Q.must s ⊆ Q.may s)
  | .tooLarge s => decide (B.high s ≤ B.lower (Q.must s))
  | .tooSmall s => decide (B.upper (Q.may s) ≤ B.low s)
  | .excludeOne s v k => decide (B.high s ≤ B.lower (insert v (Q.must s))) && verify G B (ban G Q s v) k
  | .split v a b c => verify G B (absent G Q v) a &&
      verify G B (select G Q false v) b && verify G B (select G Q true v) c

theorem verify_sound {G B} (W : Model G B) (tr : Trace) {Q : Box}
    (ok : verify G B Q tr = true) (fit : Fits W.X Q) : False := by
  induction tr generalizing Q with
  | collision s =>
    have h := of_decide_eq_true ok
    exact h (Subset.trans (fit s).1 (fit s).2)
  | tooLarge s =>
    have h : B.high s ≤ B.lower (Q.must s) := of_decide_eq_true ok
    exact (not_le_of_gt (W.intervals s).2) (h.trans (W.lower_ok s _ (fit s).1))
  | tooSmall s =>
    have h : B.upper (Q.may s) ≤ B.low s := of_decide_eq_true ok
    exact (not_le_of_gt (W.intervals s).1) ((W.upper_ok s _ (fit s).2).trans h)
  | excludeOne s v rest ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply ih ok.2 (ban_sound W fit ?_)
    intro hv
    exact (not_le_of_gt (W.intervals s).2)
      (ok.1.trans (W.lower_ok s _ (insert_subset hv (fit s).1)))
  | split v a b c ia ib ic =>
    simp only [verify,Bool.and_eq_true] at ok
    by_cases hl : v ∈ W.X false
    · exact ib ok.1.2 (select_sound W fit hl)
    by_cases hr : v ∈ W.X true
    · exact ic ok.2 (select_sound W fit hr)
    exact ia ok.1.1 (absent_sound W fit (fun s => by cases s <;> assumption))

#print axioms verify_sound
end JointSearch
