import JointSearchEuler

/-! Enumerate compulsory placements before any search over optional labels. -/
namespace JointSearch
open Finset

def pairs : List (List ℕ) → List (Finset ℕ × Finset ℕ)
  | [] => [(∅,∅)]
  | g::gs =>
    let tail := pairs gs
    tail.map (fun p => (g.toFinset ∪ p.1,p.2)) ++
      tail.map (fun p => (p.1,g.toFinset ∪ p.2))

theorem pairs_complete {X : Bool → Finset ℕ} (gs : List (List ℕ))
    (assigned : ∀ g∈gs, ∃ s, ∀ p∈g,p∈X s) :
    ∃ pair∈pairs gs, pair.1 ⊆ X false ∧ pair.2 ⊆ X true := by
  induction gs with
  | nil => exact ⟨(∅,∅),by simp [pairs],empty_subset _,empty_subset _⟩
  | cons g gs ih =>
    obtain ⟨⟨a,b⟩,ht,ha,hb⟩ := ih (fun h hx => assigned h (List.mem_cons_of_mem g hx))
    obtain ⟨s,h⟩ := assigned g List.mem_cons_self
    have hg : g.toFinset ⊆ X s := fun p hp => h p (List.mem_toFinset.mp hp)
    cases s
    · exact ⟨(g.toFinset∪a,b),List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(a,b),ht,rfl⟩)),union_subset hg ha,hb⟩
    · exact ⟨(a,g.toFinset∪b),List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(a,b),ht,rfl⟩)),ha,union_subset hg hb⟩

def rowMasses (gs : List (List ℕ)) : List (ℚ × ℚ) :=
  (pairs gs).map (fun p => (euler p.1,euler p.2))

def ratio (d : ℕ) : ℚ := ((257^d : ℕ):ℚ)/((2^(Nat.log2 (257^d)) : ℕ):ℚ)
def radius : ℚ := 1/2^36

def plausible (rows : List (ℚ×ℚ)) (d : ℕ) : Bool :=
  let r := ratio d
  rows.any (fun p => decide (p.1 < r+radius ∧ p.2 < 2/r+radius))

theorem plausible_of_assignment (gs : List (List ℕ)) {rows : List (ℚ×ℚ)}
    (listed : rowMasses gs = rows) {X : Bool → Finset ℕ}
    (assigned : ∀ g∈gs, ∃ s, ∀ p∈g,p∈X s) {d : ℕ}
    (left : euler (X false) < ratio d+radius) (right : euler (X true) < 2/ratio d+radius) :
    plausible rows d = true := by
  obtain ⟨p,hp,ha,hb⟩ := pairs_complete gs assigned
  rw [←listed]
  apply List.any_eq_true.mpr
  refine ⟨(euler p.1,euler p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  apply decide_eq_true
  have mon {a b : Finset ℕ} (sub : a⊆b) : euler a ≤ euler b :=
    prod_le_prod_of_subset_of_one_le sub (fun _ _ => by dsimp [JointClosedCut.mass]; positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  exact ⟨(mon ha).trans_lt left,(mon hb).trans_lt right⟩

#print axioms plausible_of_assignment
end JointSearch
