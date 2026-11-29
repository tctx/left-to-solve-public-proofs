import PrimeLabelExclusions
import OrdinaryResidueLabels
import BinaryCollisionLabels

/-! The combined sieve uses all 142 square-shift rows, 29 ordinary-residue
labels, and the supplier collisions at 5 and 13. The label 7 occurs in the
residue list and does not contribute a second factor. -/
namespace CombinedPrimeLabelSieve
open Finset

def additional : List ℕ := Fixed257RootResidues.residueLabels ++ [5,13]
def labels : List ℕ := PrimeLabelExclusions.labels ++ additional
def period : ℕ := 2*labels.prod

/-- All three exclusion proofs apply in the true repeated-257 branch. -/
theorem excludes_labels {m e : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (val : (2^(8*m)+1).factorization 257=1) : ∀l∈labels, ¬l∣m := by
  intro l hl
  rcases List.mem_append.mp hl with base | extra
  · exact PrimeLabelExclusions.excludes_labels odd hP bal l base
  rcases List.mem_append.mp extra with residue | collision
  · exact Fixed257RootResidues.residue_labels_excluded odd hP bal val l residue
  simp only [List.mem_cons,List.not_mem_nil,or_false] at collision
  rcases collision with rfl | rfl
  · exact BinaryCollisionExclusions.no_5 odd hP bal
  · exact BinaryCollisionExclusions.no_13 odd hP bal

private theorem additional_data {p : ℕ} (hp : p∈additional) : p.Prime ∧ Odd p := by
  have prime : p.Prime := by
    simp only [additional,Fixed257RootResidues.residueLabels,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hp
    rcases hp with residue | collision
    · rcases residue with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · rcases collision with rfl | rfl <;> norm_num1
  refine ⟨prime,prime.odd_of_ne_two ?_⟩
  intro eq
  exact (by decide +kernel : 2∉additional) (eq ▸ hp)

private theorem label_data {p : ℕ} (hp : p∈labels) : p.Prime ∧ Odd p :=
  (List.mem_append.mp hp).elim PrimeLabelExclusions.label_data additional_data

set_option maxRecDepth 100000 in
theorem label_count : labels.length=173 ∧ labels.Nodup := by decide +kernel

theorem survives_iff (m : ℕ) : period.Coprime m ↔ Odd m ∧ ∀l∈labels,¬l∣m := by
  rw [period,Nat.coprime_mul_iff_left,Nat.coprime_two_left,Nat.coprime_list_prod_left_iff]
  exact and_congr_right fun _ => forall_congr' fun l => forall_congr' fun h =>
    (label_data h).1.coprime_iff_not_dvd

theorem candidate_survives {m e : ℕ} {P : Finset ℕ} (odd : Odd m)
    (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p))
    (val : (2^(8*m)+1).factorization 257=1) : period.Coprime m :=
  (survives_iff m).mpr ⟨odd,excludes_labels odd hP bal val⟩

private theorem totient_product (L : List ℕ) (distinct : L.Nodup)
    (prime : ∀l∈L,l.Prime) : L.prod.totient = (L.map (·-1)).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp distinct
    have hp := prime p (by simp)
    have hpL (q : ℕ) (h : q∈L) := prime q (List.mem_cons_of_mem _ h)
    have cop : p.Coprime L.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hpL q hq)).mpr (fun eq => absent (eq ▸ hq))
    simp only [List.prod_cons,List.map_cons,Nat.totient_mul cop,Nat.totient_prime hp,
      ih unique hpL]

/-- Number of passing classes in one full period; exactly `labels.prod` classes are odd. -/
theorem survivors_per_period :
    ((Finset.range period).filter fun m => period.Coprime m).card = (labels.map (·-1)).prod := by
  have odds : Odd labels.prod := Nat.coprime_two_left.mp
    (Nat.coprime_list_prod_right_iff.mpr fun p hp => Nat.coprime_two_left.mpr (label_data hp).2)
  rw [←Nat.totient_eq_card_coprime,period,Nat.totient_two_mul_of_odd odds]
  exact totient_product labels label_count.2 (fun p h => (label_data h).1)

private theorem odd_count (n : ℕ) : ((Finset.range (2*n)).filter Odd).card = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have even : ¬ Odd (2*n) := by rintro ⟨k,hk⟩; omega
    have odd : Odd (2*n+1) := ⟨n,by omega⟩
    have absent : 2*n+1 ∉ (Finset.range (2*n)).filter Odd := by
      intro h
      have mem := Finset.mem_range.mp (Finset.mem_filter.mp h).1
      omega
    rw [Nat.mul_succ,show 2*n+2=(2*n+1)+1 by omega,Finset.range_add_one,Finset.range_add_one]
    simp only [Finset.filter_insert,if_pos odd,if_neg even,Finset.card_insert_of_notMem absent,ih]

theorem odd_per_period : ((Finset.range period).filter Odd).card = labels.prod :=
  odd_count labels.prod

set_option maxRecDepth 100000 in
theorem period_counts : labels.prod = 834968846283757824393290364328805155828676457093575228103665692019917265643306723956781318505969853971209110614631779340291791776989552798124331543273897817146909199149366943155126013619594574548258111717118715193245750915171382159324933332127585872183968702823098549687114102106674418834403727972605317753552982031516380169047808011605420118107345968131188511732724970777327794719936615229306377141651515077112219279329480808371379287668704815532120242083016798703092602896685886140854201112223094305296259871524238240412813465 ∧
    (labels.map (·-1)).prod = 222682058492888408425384337449519120682289045123141931756371355283889215455476484328180446203715280224151375138979074534933547239558611347869597805006461383361930668707320990849910911225969842785920679810316688957788579972474208699497601628318897302654639128953240568253080020022256196876419587142205942555091265809648112707397719843769192020636732018412235306744393574226736412094517649494532565843127824119437216471542981876876368794385919102680479971503457248174153924608000000000000000000000000000000000000000000000000000000 := by decide +kernel

/-- Exact excluded fraction among odd residues in one complete period. -/
theorem excluded_fraction :
    1 - (((Finset.range period).filter fun m => period.Coprime m).card : ℚ) /
      (((Finset.range period).filter Odd).card : ℚ) =
      (53900492726239496099567543426535177493856933044865177909580649789032586077935788322495679625726654642337905312251252310206365980830728803736888330037747822130715658766531530085471639626774048956587156311275991568087401592542674281802136616647000310999339740957474821260334732329167419716654831118301623729932885300583930827481793034540905867242273729580279692817964691554586610599161914286246351381265972521057726867644005485486148213705804764658358844255259188074480104092062743 : ℚ) /
      73503516853814761614050453739555475968931813771800081189610233348149078093868422426378958677301889629262717535755960336550096050869355338756636133568294485544932239813520086519081902869753089778016343284460937027403669589918175794925580331370958930415788767317221282745031161067512758109058128135682696679116213766412784217750287922572562592713337182228448512867190133277140396750409350095653079117005270518785811793006056967086148213705804764658358844255259188074480104092062743 := by
  rw [survivors_per_period,odd_per_period,period_counts.1,period_counts.2]
  decide +kernel

#print axioms candidate_survives
#print axioms label_count
#print axioms period_counts
#print axioms excluded_fraction
end CombinedPrimeLabelSieve
