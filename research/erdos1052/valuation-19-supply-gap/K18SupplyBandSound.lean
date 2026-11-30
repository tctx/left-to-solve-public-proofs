import K18SupplyBand
import ScaledPhysical
import RepeatedRootSupplyGap

/-! Connect small ordinary child products to the verified dyadic residue classes. -/
namespace K18SupplyBand
open Finset BinaryFibreFactorization LargestChildForest RepeatedPhysicalWeight
open H3PhysicalInventory

private theorem walk_hit {xs : List Nat} {v cap d : ℕ} (h : walk v cap xs=true)
    (mem : d∈productsFrom xs cap) : permitted (v*d)=true := by
  induction xs generalizing v cap d with
  | nil =>
    have one : d=1 := by simpa [productsFrom] using mem
    simpa [walk,one] using h
  | cons q qs ih =>
    by_cases big : cap<q
    · have one : d=1 := by simpa [productsFrom,big] using mem
      simpa [one,walk,big] using h
    · rw [walk,if_neg big] at h
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
      rw [productsFrom,if_neg big,List.mem_append] at mem
      rcases mem with h|h
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        simpa only [Nat.mul_assoc] using ih left hx
      · exact ih right h

private theorem sum_mem {S : Finset ℕ} {xs : List ℕ} (sub : ∀p∈S,p∈xs) :
    (∑p∈S,p) ∈ sums xs := by
  classical
  induction xs generalizing S with
  | nil =>
    have e : S=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp=>by simpa using sub p hp)
    simp [sums,e]
  | cons a xs ih =>
    rw [sums,List.mem_append]
    by_cases ha : a∈S
    · have rest : ∀q∈S.erase a,q∈xs := fun q hq=>
        (List.mem_cons.mp (sub q (mem_of_mem_erase hq))).resolve_left (ne_of_mem_erase hq)
      exact Or.inr (List.mem_map.mpr ⟨_,ih rest,add_sum_erase S (fun p=>p) ha⟩)
    · exact Or.inl (ih (fun q hq=>(List.mem_cons.mp (sub q hq)).resolve_left (fun e=>ha (e ▸ hq))))

theorem no_zero {a : ℕ} (ha : a∈allowed) (S : Finset ℕ)
    (sub : ∀p∈S,p∈allowed ∧ p%M=a%M) (pos : 0<∑x∈S,x) : (∑x∈S,x)%257≠0 := by
  have inb : ∀p∈S,p∈bucket a := fun p hp=>List.mem_filter.mpr
    ⟨(sub p hp).1,beq_iff_eq.mpr (sub p hp).2⟩
  have pass := List.all_eq_true.mp (List.all_eq_true.mp buckets a ha : good a=true) _ (sum_mem inb)
  simpa [Nat.ne_of_gt pos] using pass

theorem one_of_class {v : ℕ} (hv : v∈allowed) (h : v%M=1) : v=1 := by
  have pass := List.all_eq_true.mp single v hv
  simpa [h] using pass

set_option maxRecDepth 100000 in
private theorem list_eq : values=H3PackedGraph.values.toList := by decide +kernel
set_option maxRecDepth 100000 in
private theorem increasing : values.Pairwise (·≤·) := List.isChain_iff_pairwise.mp (by decide +kernel)

theorem small_mem {P T : Finset ℕ} {a e p : ℕ} (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠257)
    (bal : (2^a+1)*(1+257^e)*(∏q∈P,(q+1))=2^(a+1)*257^e*(∏q∈P,q))
    (mandatory : H3Floor.core⊆P) (sub : T⊆P)
    (bound : supply T p≤H) (dig : supply T p%256=1) : supply T p∈allowed := by
  have pos (q) (hq:q∈children T p) : 0<q := (pr q (sub (mem_filter.mp hq).1)).1.pos
  have positive : 0<supply T p := Finset.prod_pos pos
  have incl (q) (hq:q∈children T p) : q∈values := by
    rw [list_eq]
    exact H3GlobalTag.covers pr bal mandatory q (sub (mem_filter.mp hq).1)
      ((Nat.le_of_dvd positive (Finset.dvd_prod_of_mem (fun z:ℕ=>z) hq)).trans bound)
  have hm := from_includes values increasing (children T p) incl pos H bound
  have pass := walk_hit checked hm
  change permitted (1*supply T p)=true at pass
  simpa [permitted,dig] using pass
#print axioms small_mem
#print axioms no_zero
end K18SupplyBand
