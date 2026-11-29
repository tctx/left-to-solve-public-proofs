import K19CutSizes

/-! Verify successive cutoff bounds on disjoint segments of the inventory. -/
namespace K19TailBlocks
open K19LocalMasks K19ComputedMasks K19ForwardMasks

def above (T : Nat) (xs : List Row) := xs.all (fun r=>decide (T<r.value))
private theorem weaken {t u : Nat} (h : t≤u) {xs : List Row} (ok : above u xs=true) :
    above t xs=true := by
  apply List.all_eq_true.mpr
  intro r mem
  exact decide_eq_true (Nat.lt_of_le_of_lt h (of_decide_eq_true (List.all_eq_true.mp ok r mem)))

private theorem join {t : Nat} {xs : List Row} {k : Nat}
    (pre : above t (xs.take k)=true) (post : above t (xs.drop k)=true) :
    above t xs=true := by
  rw [←List.take_append_drop k xs]
  exact List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨pre,post⟩)

def checks : Bool :=
  above (10^8) ((rows.drop 96).take 288) &&
  above (10^11) ((rows.drop 384).take 864) &&
  above (10^13) (rows.drop 1248)

theorem sufficient (ok : checks=true) :
    omittedAbove 2 (10^8)=true ∧ omittedAbove 8 (10^11)=true ∧ omittedAbove 26 (10^13)=true := by
  obtain ⟨⟨small,mid⟩,large⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  have h11 : above (10^11) (rows.drop 384)=true := by
    apply join mid
    rw [List.drop_drop]
    exact weaken (by decide : 10^11≤10^13) large
  have h8 : above (10^8) (rows.drop 96)=true := by
    apply join small
    rw [List.drop_drop]
    exact weaken (by decide : 10^8≤10^11) h11
  simpa only [omittedAbove,K19CutSizes.size8,K19CutSizes.size11,K19CutSizes.size13,above] using And.intro h8 (And.intro h11 large)
#print axioms sufficient
end K19TailBlocks
