import Mathlib.Data.Finset.Card

/- Distinct seed primes cannot consume the same ordinary descendant when every
ordinary child has a unique source. Edges point from a prime to a shift factor. -/
namespace BinaryTraceDisjoint

inductive Trace {α : Type*} (edge : α → α → Prop) (r : α) : α → Prop
  | root : Trace edge r r
  | next {p q} : Trace edge r p → edge p q → Trace edge r q

theorem unique_root {α : Type*} {edge : α → α → Prop} {r s q : α}
    (unique : ∀ {p p' q}, edge p q → edge p' q → p=p')
    (start : ∀ p, ¬edge p r) (start' : ∀ p, ¬edge p s)
    (one : Trace edge r q) (two : Trace edge s q) : r=s := by
  induction one with
  | root =>
    cases two with
    | root => rfl
    | next _ edge => exact (start _ edge).elim
  | next path last ih =>
    cases two with
    | root => exact (start' _ last).elim
    | next prev final =>
      have eq := unique last final
      cases eq
      exact ih prev

/-- A distinct root for each index, and a wide descendant for each root,
give a lower bound on the size of the finite set of wide primes. -/
theorem count_le {α ι : Type*} [DecidableEq ι] (I : Finset ι) (W : Finset α)
    (root : ι → α) (edge : α → α → Prop)
    (unique : ∀ {p p' q}, edge p q → edge p' q → p=p')
    (fresh : ∀ i∈I, ∀ p, ¬edge p (root i))
    (distinct : Set.InjOn root (↑I : Set ι))
    (reach : ∀ i∈I, ∃ q∈W, Trace edge (root i) q) : I.card ≤ W.card := by
  classical
  let f (i : I) : W := ⟨Classical.choose (reach i i.property),
    (Classical.choose_spec (reach i i.property)).1⟩
  have hit (i : I) : Trace edge (root i) (f i).val :=
    (Classical.choose_spec (reach i i.property)).2
  apply Finset.card_le_card_of_injective (f:=f)
  intro i j eq
  have endpoints := congrArg Subtype.val eq
  have roots := @unique_root α edge (root i) (root j) (f i).val (fun a b => unique a b) (fresh i i.property) (fresh j j.property)
    (hit i) (endpoints.symm ▸ hit j)
  exact Subtype.ext (distinct i.property j.property roots)

#print axioms unique_root
#print axioms count_le
end BinaryTraceDisjoint
