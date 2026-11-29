import PrimePowerElevenForest
import RepeatedBaseElevenFork

/-! Two leaves in each eligible prime-power cyclotomic source forest. -/
namespace PrimePowerSourceLeaves
open Finset LargestChildForest ElevenPrimePowerResidues

theorem two_leaves {P : Finset ℕ} {e k q j : ℕ} (G : Forest P (fibre k q j) e)
    (hk : 4≤k) (pq : q.Prime) (odd : Odd q) (hj : 0<j)
    (branch : q%5=2 ∨ q%5=3 ∨ q%5=4 ∨ (q=5 ∧ j=1)) :
    2≤(P.filter (fun p=>children P p=∅)).card := by
  classical
  let A := fibre k q j
  obtain ⟨cut,res,modulus⟩ := residues hk pq odd hj branch
  let S := factors P A
  have prod : A=∏v∈S,v := G.root_product
  have nonempty : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,prod_empty] at prod
    exact cut (by change A%11≠1 at cut; rw [show fibre k q j = 1 from prod])
  have bound := RepeatedBaseElevenFork.roots_and_forks_le_leaves G
  change S.card+_≤_ at bound
  by_cases many : 1<S.card
  · omega
  have one : S.card=1 := by have := card_pos.mpr nonempty; omega
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  have aw : A=w := by simpa [hw] using prod
  have root : A∈P := by
    have mem : w∈S := hw ▸ mem_singleton_self _
    exact aw ▸ (mem_filter.mp mem).1
  obtain ⟨x,h,_,_,vis,_,p,hp,r,hr,pd,rd,lt⟩ := PrimePowerElevenForest.forced_fork G root cut res modulus
  have fork : 1<(children P (x h)).card := one_lt_card.mpr
    ⟨p,mem_filter.mpr ⟨hp,pd⟩,r,mem_filter.mpr ⟨hr,rd⟩,lt.ne⟩
  have positive : 0<(P.filter (fun p=>1<(children P p).card)).card := card_pos.mpr
    ⟨x h,mem_filter.mpr ⟨vis h le_rfl,fork⟩⟩
  omega

#print axioms two_leaves
end PrimePowerSourceLeaves
