import Fixed257ActualDivisorCount
import Mathlib.Data.List.Prime

/-! Prime-label exclusions from the finite shift-chain witness table. Each row
is checked by ordinary kernel reduction. The mathematical rule works at
any positive exponent and does not require a bound on the candidate. -/
namespace PrimeLabelExclusions
open Finset

structure Row where
  label : ℕ
  root : ℕ
  path : List ℕ
  finalPrime : ℕ
  deriving DecidableEq

private def primes1 : List ℕ := [3, 5, 7, 11, 13, 17, 23, 29, 37, 47, 53, 67]
private theorem primes1_sound (p : ℕ) (h : p∈primes1) : p.Prime := by
  simp only [primes1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes2 : List ℕ := [71, 89, 97, 101, 103, 107, 113, 131, 163, 173, 179, 191]
private theorem primes2_sound (p : ℕ) (h : p∈primes2) : p.Prime := by
  simp only [primes2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes3 : List ℕ := [193, 197, 223, 227, 233, 239, 241, 263, 269, 277, 283, 293]
private theorem primes3_sound (p : ℕ) (h : p∈primes3) : p.Prime := by
  simp only [primes3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes4 : List ℕ := [317, 331, 359, 383, 397, 419, 443, 457, 463, 503, 521, 523]
private theorem primes4_sound (p : ℕ) (h : p∈primes4) : p.Prime := by
  simp only [primes4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes5 : List ℕ := [547, 557, 571, 587, 613, 641, 647, 673, 683, 701, 739, 751]
private theorem primes5_sound (p : ℕ) (h : p∈primes5) : p.Prime := by
  simp only [primes5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes6 : List ℕ := [757, 809, 821, 827, 857, 863, 907, 941, 953, 971, 1013, 1019]
private theorem primes6_sound (p : ℕ) (h : p∈primes6) : p.Prime := by
  simp only [primes6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes7 : List ℕ := [1087, 1091, 1097, 1151, 1163, 1171, 1181, 1193, 1223, 1229, 1249, 1283]
private theorem primes7_sound (p : ℕ) (h : p∈primes7) : p.Prime := by
  simp only [primes7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes8 : List ℕ := [1303, 1321, 1427, 1453, 1483, 1499, 1511, 1549, 1553, 1559, 1567, 1571]
private theorem primes8_sound (p : ℕ) (h : p∈primes8) : p.Prime := by
  simp only [primes8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes9 : List ℕ := [1657, 1667, 1693, 1697, 1721, 1733, 1759, 1777, 1789, 1871, 1873, 1879]
private theorem primes9_sound (p : ℕ) (h : p∈primes9) : p.Prime := by
  simp only [primes9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes10 : List ℕ := [1907, 1913, 1933, 1993, 1997, 2003, 2089, 2137, 2281, 2309, 2311, 2339]
private theorem primes10_sound (p : ℕ) (h : p∈primes10) : p.Prime := by
  simp only [primes10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes11 : List ℕ := [2347, 2371, 2393, 2417, 2459, 2473, 2531, 2539, 2549, 2551, 2621, 2677]
private theorem primes11_sound (p : ℕ) (h : p∈primes11) : p.Prime := by
  simp only [primes11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes12 : List ℕ := [2683, 2699, 2719, 2729, 2731, 2741, 2749, 2789, 2791, 2801, 2819, 2879]
private theorem primes12_sound (p : ℕ) (h : p∈primes12) : p.Prime := by
  simp only [primes12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes13 : List ℕ := [2897, 2917, 2999, 3011, 3023, 3109, 3119, 3181, 3187, 3313, 3391, 3413]
private theorem primes13_sound (p : ℕ) (h : p∈primes13) : p.Prime := by
  simp only [primes13,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes14 : List ℕ := [3461, 3469, 3517, 3539, 3541, 3607, 3617, 3691, 3727, 3739, 3797, 3803]
private theorem primes14_sound (p : ℕ) (h : p∈primes14) : p.Prime := by
  simp only [primes14,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes15 : List ℕ := [3821, 3947, 3989, 4051, 4073, 4133, 4231, 4273, 4349, 4373, 4513, 4603]
private theorem primes15_sound (p : ℕ) (h : p∈primes15) : p.Prime := by
  simp only [primes15,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes16 : List ℕ := [4639, 4657, 4679, 4723, 4733, 4801, 4999, 5167, 5209, 5569, 5711, 6113]
private theorem primes16_sound (p : ℕ) (h : p∈primes16) : p.Prime := by
  simp only [primes16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes17 : List ℕ := [6581, 6761, 6763, 6899, 7297, 7499, 7649, 7703, 7883, 10333, 10477, 11863]
private theorem primes17_sound (p : ℕ) (h : p∈primes17) : p.Prime := by
  simp only [primes17,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes18 : List ℕ := [13331, 14939, 16253, 17573, 17729, 20357, 22433, 27617, 30113, 30497, 32609, 32771]
private theorem primes18_sound (p : ℕ) (h : p∈primes18) : p.Prime := by
  simp only [primes18,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes19 : List ℕ := [34913, 35597, 38113, 38177, 39233, 39769, 40577, 41057, 41729, 43781, 44497, 47297]
private theorem primes19_sound (p : ℕ) (h : p∈primes19) : p.Prime := by
  simp only [primes19,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes20 : List ℕ := [47969, 48989, 49697, 50033, 50273, 50849, 53323, 55073, 55457, 58049, 58913, 64609]
private theorem primes20_sound (p : ℕ) (h : p∈primes20) : p.Prime := by
  simp only [primes20,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes21 : List ℕ := [65809, 72673, 79393, 79537, 80449, 80513, 81569, 83873, 85243, 86369, 88993, 89633]
private theorem primes21_sound (p : ℕ) (h : p∈primes21) : p.Prime := by
  simp only [primes21,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes22 : List ℕ := [92623, 96353, 96737, 99233, 99809, 110753, 112577, 114577, 118529, 121697, 122273, 122449]
private theorem primes22_sound (p : ℕ) (h : p∈primes22) : p.Prime := by
  simp only [primes22,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes23 : List ℕ := [122561, 127649, 130337, 131489, 131617, 132257, 159073, 160033, 162529, 164449, 166081, 171329]
private theorem primes23_sound (p : ℕ) (h : p∈primes23) : p.Prime := by
  simp only [primes23,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes24 : List ℕ := [185569, 186689, 225089, 229153, 230849, 244897, 252823, 253633, 279121, 288833, 305377, 319937]
private theorem primes24_sound (p : ℕ) (h : p∈primes24) : p.Prime := by
  simp only [primes24,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes25 : List ℕ := [354337, 358747, 364513, 364961, 379649, 383521, 389947, 406177, 437809, 446561, 498881, 509921]
private theorem primes25_sound (p : ℕ) (h : p∈primes25) : p.Prime := by
  simp only [primes25,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes26 : List ℕ := [511457, 554641, 558241, 591259, 600833, 611297, 686177, 702017, 720961, 731233, 765313, 768161]
private theorem primes26_sound (p : ℕ) (h : p∈primes26) : p.Prime := by
  simp only [primes26,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes27 : List ℕ := [784961, 867617, 875617, 918913, 944417, 959681, 1025537, 1052897, 1077697, 1078849, 1093889, 1109281]
private theorem primes27_sound (p : ℕ) (h : p∈primes27) : p.Prime := by
  simp only [primes27,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes28 : List ℕ := [1211489, 1246433, 1261489, 1341217, 1346753, 1358977, 1403393, 1419809, 1425953, 1452833, 1495073, 1665121]
private theorem primes28_sound (p : ℕ) (h : p∈primes28) : p.Prime := by
  simp only [primes28,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes29 : List ℕ := [1668241, 1669697, 1670017, 1691297, 1970401, 2057537, 2152481, 2160833, 2170241, 2218561, 2256673, 2339681]
private theorem primes29_sound (p : ℕ) (h : p∈primes29) : p.Prime := by
  simp only [primes29,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes30 : List ℕ := [2440961, 2522977, 2690657, 2706241, 2762401, 2778689, 2781089, 3016417, 3302177, 3324961, 3336481, 3539521]
private theorem primes30_sound (p : ℕ) (h : p∈primes30) : p.Prime := by
  simp only [primes30,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primes31 : List ℕ := [3547553, 3641857, 3647393, 3667553, 3710561, 3786401, 3792673, 3853249, 3859649, 3940801]
private theorem primes31_sound (p : ℕ) (h : p∈primes31) : p.Prime := by
  simp only [primes31,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1

private def primeTable : List ℕ := primes1 ++ (primes2 ++ (primes3 ++ (primes4 ++ (primes5 ++ (primes6 ++ (primes7 ++ (primes8 ++ (primes9 ++ (primes10 ++ (primes11 ++ (primes12 ++ (primes13 ++ (primes14 ++ (primes15 ++ (primes16 ++ (primes17 ++ (primes18 ++ (primes19 ++ (primes20 ++ (primes21 ++ (primes22 ++ (primes23 ++ (primes24 ++ (primes25 ++ (primes26 ++ (primes27 ++ (primes28 ++ (primes29 ++ (primes30 ++ (primes31))))))))))))))))))))))))))))))

private theorem join_primes {a b : List ℕ} (ha : ∀p∈a,p.Prime) (hb : ∀p∈b,p.Prime) :
    ∀p∈a++b,p.Prime := by
  intro p hp
  exact (List.mem_append.mp hp).elim (ha p) (hb p)

private theorem primeTable_sound : ∀p∈primeTable,p.Prime :=
  join_primes primes1_sound (join_primes primes2_sound (join_primes primes3_sound (join_primes primes4_sound (join_primes primes5_sound (join_primes primes6_sound (join_primes primes7_sound (join_primes primes8_sound (join_primes primes9_sound (join_primes primes10_sound (join_primes primes11_sound (join_primes primes12_sound (join_primes primes13_sound (join_primes primes14_sound (join_primes primes15_sound (join_primes primes16_sound (join_primes primes17_sound (join_primes primes18_sound (join_primes primes19_sound (join_primes primes20_sound (join_primes primes21_sound (join_primes primes22_sound (join_primes primes23_sound (join_primes primes24_sound (join_primes primes25_sound (join_primes primes26_sound (join_primes primes27_sound (join_primes primes28_sound (join_primes primes29_sound (join_primes primes30_sound (primes31_sound))))))))))))))))))))))))))))))

private def Ordinary (p : ℕ) := p∈primeTable ∧ p≠2 ∧ p≠257
private instance (p : ℕ) : Decidable (Ordinary p) := by unfold Ordinary; infer_instance

private def steps (p q : ℕ) : List ℕ → Bool
  | [] => decide (q*q ∣ p+1)
  | r::rs => decide (Ordinary r ∧ r∣p+1) && steps r q rs

private def valid (w : Row) : Bool :=
  decide (w.label∈primeTable ∧ Odd w.label ∧ Ordinary w.root ∧ Ordinary w.finalPrime ∧
    w.root ∣ 256^w.label+1) && steps w.root w.finalPrime w.path

private theorem descend {q : ℕ} (hq : Ordinary q) {P : Finset ℕ}
    (closed : ∀p∈P, ∀r, Ordinary r → r∣p+1 → r∈P)
    (simple : ∀r, Ordinary r → ∀p∈P, ¬r*r∣p+1) (rs : List ℕ)
    {p : ℕ} (inside : p∈P) (check : steps p q rs = true) : False := by
  induction rs generalizing p with
  | nil => exact simple q hq p inside (of_decide_eq_true check)
  | cons r rs ih =>
    obtain ⟨⟨ord,dvd⟩,rest⟩ : (Ordinary r ∧ r∣p+1) ∧ steps r q rs = true := by
      simpa only [steps,Bool.and_eq_true,decide_eq_true_eq] using check
    exact ih (closed p inside r ord dvd) rest

private theorem exclude_row {w : Row} (cert : valid w = true) {m e : ℕ} {P : Finset ℕ}
    (odd : Odd m) (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p)) : ¬w.label∣m := by
  have checked := (Bool.and_eq_true_iff.mp cert)
  obtain ⟨_,_,rootOrd,lastOrd,start⟩ := of_decide_eq_true checked.1
  have chain := checked.2
  rintro ⟨k,hk⟩
  have oddK := (Nat.odd_mul.mp (hk ▸ odd)).2
  have lift : 256^w.label+1∣256^m+1 := by
    rw [hk,pow_mul]
    simpa only [one_pow] using oddK.nat_add_dvd_pow_add_pow (256^w.label) 1
  have rootD : w.root∣2^(8*m)+1 := by
    rw [pow_mul, show (2:ℕ)^8=256 by decide]
    exact start.trans lift
  have zp : Nat.Prime 257 := by norm_num
  have core (r : ℕ) (hr : r.Prime) (d : r∣257^e) : r∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr zp).mp (hr.dvd_of_dvd_pow d))
  have hp' (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  obtain ⟨shift,seed,_,_,_,sq,_,_⟩ := OriginalSupply.facts hp' core bal
  have outside {p : ℕ} (h : Ordinary p) : p∉({257}:Finset ℕ) := by simpa using h.2.2
  exact descend lastOrd (fun p hp r hr => shift r (primeTable_sound r hr.1) hr.2.1 (outside hr) p hp)
    (fun r hr p hp => sq r (primeTable_sound r hr.1) hr.2.1 (outside hr) p hp) w.path
    (seed _ (primeTable_sound _ rootOrd.1) rootOrd.2.1 (outside rootOrd) rootD) chain

private def block1 : List Row := [
  ⟨3, 97, [], 7⟩,
  ⟨11, 229153, [114577, 971], 3⟩,
  ⟨17, 383521, [1697, 283, 71], 3⟩,
  ⟨29, 5569, [557], 3⟩,
  ⟨37, 80513, [], 3⟩,
  ⟨47, 3853249, [], 5⟩,
  ⟨53, 1697, [283, 71], 3⟩,
  ⟨103, 88993, [44497, 1171, 293], 7⟩,
  ⟨113, 3617, [], 3⟩,
  ⟨131, 1211489, [], 3⟩]
set_option maxRecDepth 100000 in
private theorem block1_valid : block1.all valid = true := by decide +kernel

private def block2 : List Row := [
  ⟨163, 41729, [107], 3⟩,
  ⟨173, 166081, [11863, 1483, 53], 3⟩,
  ⟨191, 6113, [1019, 17], 3⟩,
  ⟨223, 784961, [], 3⟩,
  ⟨227, 50849, [], 3⟩,
  ⟨233, 2781089, [], 3⟩,
  ⟨239, 7649, [], 3⟩,
  ⟨263, 58913, [], 3⟩,
  ⟨277, 17729, [], 3⟩,
  ⟨317, 40577, [6763, 89], 3⟩]
set_option maxRecDepth 100000 in
private theorem block2_valid : block2.all valid = true := by decide +kernel

private def block3 : List Row := [
  ⟨331, 3336481, [1668241, 521], 3⟩,
  ⟨383, 122561, [], 3⟩,
  ⟨397, 38113, [17], 3⟩,
  ⟨419, 80449, [], 5⟩,
  ⟨443, 99233, [], 3⟩,
  ⟨457, 131617, [65809, 6581, 1097], 3⟩,
  ⟨463, 118529, [], 3⟩,
  ⟨523, 686177, [], 3⟩,
  ⟨547, 1452833, [], 3⟩,
  ⟨571, 164449, [], 5⟩]
set_option maxRecDepth 100000 in
private theorem block3_valid : block3.all valid = true := by decide +kernel

private def block4 : List Row := [
  ⟨587, 131489, [], 3⟩,
  ⟨613, 39233, [503], 3⟩,
  ⟨641, 2522977, [1261489, 1249], 5⟩,
  ⟨673, 64609, [71], 3⟩,
  ⟨701, 22433, [3739, 17], 3⟩,
  ⟨739, 47297, [7883], 3⟩,
  ⟨751, 720961, [32771, 2731, 683], 3⟩,
  ⟨757, 72673, [179], 3⟩,
  ⟨821, 3940801, [1970401], 17⟩,
  ⟨827, 79393, [53], 3⟩]
set_option maxRecDepth 100000 in
private theorem block4_valid : block4.all valid = true := by decide +kernel

private def block5 : List Row := [
  ⟨857, 3647393, [], 3⟩,
  ⟨863, 27617, [4603, 1151], 3⟩,
  ⟨907, 58049, [], 3⟩,
  ⟨941, 30113, [], 3⟩,
  ⟨953, 30497, [17], 3⟩,
  ⟨1013, 3792673, [10477], 13⟩,
  ⟨1019, 32609, [1087, 17], 3⟩,
  ⟨1091, 34913, [], 23⟩,
  ⟨1151, 2762401, [1733], 17⟩,
  ⟨1163, 558241, [279121, 67, 17], 3⟩]
set_option maxRecDepth 100000 in
private theorem block5_valid : block5.all valid = true := by decide +kernel

private def block6 : List Row := [
  ⟨1193, 38177, [], 3⟩,
  ⟨1223, 2152481, [358747, 6899], 5⟩,
  ⟨1229, 3539521, [252823], 13⟩,
  ⟨1283, 41057, [], 3⟩,
  ⟨1303, 875617, [437809, 43781, 7297, 89], 3⟩,
  ⟨1321, 253633, [4373], 3⟩,
  ⟨1427, 867617, [], 3⟩,
  ⟨1453, 511457, [85243, 101, 17], 3⟩,
  ⟨1483, 379649, [], 5⟩,
  ⟨1499, 47969, [], 3⟩]
set_option maxRecDepth 100000 in
private theorem block6_valid : block6.all valid = true := by decide +kernel

private def block7 : List Row := [
  ⟨1553, 49697, [], 3⟩,
  ⟨1559, 498881, [17], 3⟩,
  ⟨1567, 702017, [], 3⟩,
  ⟨1571, 50273, [], 3⟩,
  ⟨1657, 159073, [79537, 39769, 97], 7⟩,
  ⟨1667, 160033, [], 7⟩,
  ⟨1693, 162529, [16253], 3⟩,
  ⟨1721, 55073, [67, 17], 3⟩,
  ⟨1733, 55457, [], 3⟩,
  ⟨1759, 112577, [647], 3⟩]
set_option maxRecDepth 100000 in
private theorem block7_valid : block7.all valid = true := by decide +kernel

private def block8 : List Row := [
  ⟨1777, 2160833, [], 13⟩,
  ⟨1789, 2690657, [], 3⟩,
  ⟨1871, 1077697, [17], 3⟩,
  ⟨1873, 1078849, [], 5⟩,
  ⟨1879, 3547553, [591259, 17], 3⟩,
  ⟨1907, 2440961, [], 3⟩,
  ⟨1913, 1346753, [193, 97], 7⟩,
  ⟨1933, 185569, [241], 11⟩,
  ⟨1993, 765313, [809], 3⟩,
  ⟨2003, 1025537, [2897], 3⟩]
set_option maxRecDepth 100000 in
private theorem block8_valid : block8.all valid = true := by decide +kernel

private def block9 : List Row := [
  ⟨2089, 2339681, [389947, 7499], 5⟩,
  ⟨2137, 2256673, [359], 3⟩,
  ⟨2281, 364961, [4679], 3⟩,
  ⟨2309, 3324961, [17], 3⟩,
  ⟨2311, 2218561, [1109281, 554641, 17], 3⟩,
  ⟨2339, 3667553, [], 3⟩,
  ⟨2347, 600833, [7703], 3⟩,
  ⟨2371, 3641857, [], 11⟩,
  ⟨2393, 918913, [53], 3⟩,
  ⟨2417, 3016417, [233], 3⟩]
set_option maxRecDepth 100000 in
private theorem block9_valid : block9.all valid = true := by decide +kernel

private def block10 : List Row := [
  ⟨2459, 1495073, [35597, 17], 3⟩,
  ⟨2473, 2057537, [48989, 71], 3⟩,
  ⟨2531, 1052897, [53], 3⟩,
  ⟨2539, 731233, [2749], 5⟩,
  ⟨2549, 81569, [2719, 17], 3⟩,
  ⟨2551, 244897, [122449], 5⟩,
  ⟨2621, 83873, [1997], 3⟩,
  ⟨2677, 171329, [5711, 17], 3⟩,
  ⟨2683, 944417, [17], 3⟩,
  ⟨2699, 86369, [2879], 3⟩]
set_option maxRecDepth 100000 in
private theorem block10_valid : block10.all valid = true := by decide +kernel

private def block11 : List Row := [
  ⟨2729, 611297, [], 3⟩,
  ⟨2741, 1403393, [1549], 5⟩,
  ⟨2789, 3302177, [50033, 269], 3⟩,
  ⟨2791, 446561, [], 3⟩,
  ⟨2801, 89633, [14939], 3⟩,
  ⟨2819, 2706241, [17573, 101, 17], 3⟩,
  ⟨2917, 186689, [], 7⟩,
  ⟨2999, 959681, [521], 3⟩,
  ⟨3011, 96353, [], 3⟩,
  ⟨3023, 96737, [701], 3⟩]
set_option maxRecDepth 100000 in
private theorem block11_valid : block11.all valid = true := by decide +kernel

private def block12 : List Row := [
  ⟨3109, 1691297, [], 3⟩,
  ⟨3119, 99809, [], 3⟩,
  ⟨3181, 305377, [107], 3⟩,
  ⟨3187, 509921, [], 3⟩,
  ⟨3313, 3710561, [521], 3⟩,
  ⟨3391, 2170241, [], 3⟩,
  ⟨3413, 1419809, [6761], 7⟩,
  ⟨3461, 110753, [], 3⟩,
  ⟨3469, 1665121, [1511], 3⟩,
  ⟨3517, 225089, [], 3⟩]
set_option maxRecDepth 100000 in
private theorem block12_valid : block12.all valid = true := by decide +kernel

private def block13 : List Row := [
  ⟨3539, 1358977, [953], 3⟩,
  ⟨3541, 1246433, [503], 3⟩,
  ⟨3607, 230849, [], 3⟩,
  ⟨3691, 354337, [7703], 3⟩,
  ⟨3727, 1669697, [], 3⟩,
  ⟨3797, 364513, [17], 3⟩,
  ⟨3803, 121697, [], 3⟩,
  ⟨3821, 122273, [], 3⟩,
  ⟨3947, 2778689, [92623, 827], 3⟩,
  ⟨3989, 127649, [], 5⟩]
set_option maxRecDepth 100000 in
private theorem block13_valid : block13.all valid = true := by decide +kernel

private def block14 : List Row := [
  ⟨4051, 1425953, [10333, 5167, 17], 3⟩,
  ⟨4073, 130337, [], 3⟩,
  ⟨4133, 132257, [67, 17], 3⟩,
  ⟨4231, 406177, [4723, 1181, 197], 3⟩,
  ⟨4273, 1093889, [5209, 521], 3⟩,
  ⟨4349, 1670017, [], 7⟩,
  ⟨4513, 288833, [], 23⟩,
  ⟨4639, 3859649, [], 3⟩,
  ⟨4657, 1341217, [53], 3⟩,
  ⟨4733, 3786401, [20357], 3⟩]
set_option maxRecDepth 100000 in
private theorem block14_valid : block14.all valid = true := by decide +kernel

private def block15 : List Row := [
  ⟨4801, 768161, [], 17⟩,
  ⟨4999, 319937, [53323, 13331, 101, 17], 3⟩]
set_option maxRecDepth 100000 in
private theorem block15_valid : block15.all valid = true := by decide +kernel

def rows : List Row := block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15

private theorem all_valid : rows.all valid = true := by
  simp only [rows,List.all_append,block1_valid, block2_valid, block3_valid, block4_valid, block5_valid, block6_valid, block7_valid, block8_valid, block9_valid, block10_valid, block11_valid, block12_valid, block13_valid, block14_valid, block15_valid, Bool.true_and]

def labels : List ℕ := rows.map Row.label

theorem excludes_labels {m e : ℕ} {P : Finset ℕ}
    (odd : Odd m) (hP : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^(8*m)+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8*m+1)*257^e*(∏p∈P,p)) :
    ∀l∈labels, ¬l∣m := by
  intro l hl
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hl
  exact exclude_row (List.all_eq_true.mp all_valid w hw) odd hP bal

/-- Prime labels are distinct and odd. Their product is half a common sieve period. -/
theorem label_data {l : ℕ} (hl : l∈labels) : l.Prime ∧ Odd l := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hl
  have yes := List.all_eq_true.mp all_valid w hw
  have facts := of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1
  exact ⟨primeTable_sound _ facts.1,facts.2.1⟩

set_option maxRecDepth 100000 in
theorem label_count : labels.length = 142 ∧ labels.Nodup := by decide +kernel

def period := 2*labels.prod

/-- The allowed residue classes encode exactly oddness and avoidance of the table. -/
theorem survives_iff (m : ℕ) : period.Coprime m ↔ Odd m ∧ ∀l∈labels,¬l∣m := by
  rw [period,Nat.coprime_mul_iff_left,Nat.coprime_two_left,Nat.coprime_list_prod_left_iff]
  exact and_congr_right fun _ => forall_congr' fun l => forall_congr' fun h =>
    (label_data h).1.coprime_iff_not_dvd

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
theorem period_counts : labels.prod = 113116494545205973146408825097411663308360385806745500789862965762560908762504248055657803717755277666377907235244263517520357154981614982521098275840605100678716311902613885133757213717684375814502892095260587840054524860133782549288442595647420352639889346300231085252252881900275823525104210232981340682837503479424343987307790281085816231547953606828750621875637440309291926028596360865356809320086674746632561922103530546407563762533 ∧
    (labels.map (·-1)).prod = 49718788764949825478718131026392770305067836908362337451013430350481019628246878313689991806860587641171100719297530086535153030850020552692592074001613237425863841523760025203681735152175014541933006990103026283175232443922787713799249096511554659827575808902762065055296422669102266220979309183490285125277186736268575764478047850836836575710676015655090717743553552953501053995267784242626560000000000000000000000000000000000000000000 := by decide +kernel

/-- Exact fraction of odd residues in a complete period excluded by this sieve. -/
theorem excluded_fraction :
    1 - (((Finset.range period).filter fun m => period.Coprime m).card : ℚ) /
      (((Finset.range period).filter Odd).card : ℚ) =
      (8974648994206156582867918103730180977456457237790794148755917857782691543106715401321202644894661795415648279239666797827598243755546885162890732047083386963697549482226665173128118628200473355287413069191798066167559947106223273803731949041789063735456342904836274065176400280220141441616634366847084852132919616431450029945828484223033884560763850804357271619140973138813769518299520938313685137 : ℚ) /
      16012895443204117134566355291824805588150540766078929290016419144514644571644592798769144928546692179540356331162500841685225345185222218029180949084105455822367965778036253669415132751198605401014787982077351953168618560386789097679648722441789540096105245301821786724296508210078787590701530999810562087672259728267750456177272796648951262155014701272197271619140973138813769518299520938313685137 := by
  rw [survivors_per_period,odd_per_period,period_counts.1,period_counts.2]
  decide +kernel

#print axioms excluded_fraction
#print axioms odd_per_period
#print axioms label_count
#print axioms survives_iff
#print axioms survivors_per_period
#print axioms period_counts
#print axioms excludes_labels
end PrimeLabelExclusions
