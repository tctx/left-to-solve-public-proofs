import JointSearchSound

namespace JointSearch
open Finset

/-- A single forward sweep propagates exclusion of ordinary children to
their suppliers. Sound even when the rows are incomplete or unordered. -/
def grow (kids : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ
  | [], banned => banned
  | p::ps,banned =>
    grow kids ps (if Disjoint (kids p) banned then banned else insert p banned)

private theorem grow_disjoint {kids : ℕ → Finset ℕ} {X : Finset ℕ}
    (closed : ∀ p∈X, kids p ⊆ X) (rows : List ℕ) {banned : Finset ℕ}
    (ok : Disjoint banned X) : Disjoint (grow kids rows banned) X := by
  induction rows generalizing banned with
  | nil => exact ok
  | cons p ps ih =>
    simp only [grow]
    apply ih
    split
    · exact ok
    · rename_i crosses
      apply disjoint_left.mpr
      intro q hq hx
      rcases mem_insert.mp hq with rfl|hq
      · apply crosses
        exact Disjoint.mono_left (closed q hx) ok.symm
      · exact disjoint_left.mp ok hq hx

def arcGraph (labels : List ℕ) (kids : ℕ → Finset ℕ) : Graph where
  above v := grow kids labels {v}
  conflict v := grow kids labels ((labels.filter fun p =>
    p ≠ v ∧ ¬ Disjoint (kids p) (kids v)).toFinset)

theorem arc_above_ok {kids : ℕ → Finset ℕ} {X : Finset ℕ}
    (closed : ∀ p∈X, kids p ⊆ X) (labels : List ℕ)
    {p v : ℕ} (up : p ∈ (arcGraph labels kids).above v) (here : p ∈ X) : v ∈ X := by
  by_contra no
  exact disjoint_left.mp (grow_disjoint closed labels (by simpa using no : Disjoint {v} X)) up here

theorem arc_clash_ok {kids : ℕ → Finset ℕ} {X Y : Finset ℕ}
    (closed : ∀ p∈Y, kids p ⊆ Y)
    (unique : ∀ p∈X,∀ q∈Y, ∀ c∈kids p, c∈kids q → p=q)
    (labels : List ℕ) {v p : ℕ} (hv : v ∈ X) (ban : p ∈ (arcGraph labels kids).conflict v) :
    p ∉ Y := by
  apply disjoint_left.mp (grow_disjoint closed labels ?_) ban
  apply disjoint_left.mpr
  intro q hq hY
  have cond : q ≠ v ∧ ¬Disjoint (kids q) (kids v) := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hq)).2
  obtain ⟨neq,hits⟩ := cond
  apply hits
  apply disjoint_left.mpr
  intro c hc hvchild
  exact neq (unique v hv q hY c hvchild hc).symm

/-- Construct a realizable search model using just the original short-edge
laws, lower/upper Euler bounds, and the two required mass windows. -/
def ofArcs {kids : ℕ → Finset ℕ} (labels : List ℕ) (B : Bounds)
    (X : Bool → Finset ℕ) (full : Bool → ℚ)
    (disj : ∀ s, Disjoint (X s) (X (!s)))
    (closed : ∀ s p, p∈X s → kids p ⊆ X s)
    (unique : ∀ s t p, p∈X s → ∀ q∈X t, ∀ c∈kids p, c∈kids q → p=q)
    (window : ∀ s, B.low s < full s ∧ full s < B.high s)
    (lower : ∀ s K, K ⊆ X s → B.lower K ≤ full s)
    (upper : ∀ s U, X s ⊆ U → full s ≤ B.upper U) : Model (arcGraph labels kids) B :=
  ⟨X,full,disj,fun s _ _ => arc_above_ok (closed s) labels,
    fun s t _ _ => arc_clash_ok (closed t) (unique s t) labels,window,lower,upper⟩

#print axioms ofArcs
end JointSearch
