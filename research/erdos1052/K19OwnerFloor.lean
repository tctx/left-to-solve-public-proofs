import K19WeightedRowsChecked

/-! Look up a certified cutoff for the least ordinary child. Unlisted
children use the boundary T+1, requiring no compositeness certificates. -/
namespace K19OwnerFloor
open K19MergeWeightTable
def pairs (rows : List Row) := rows.map fun r=>(r.q,r.lower)
def lower (T : Nat) (rows : List Row) (q : Nat) := ((pairs rows).lookup q).getD (T+1)

theorem realized {T q p : Nat} (rows : List Row) (checked : rows.all (good T)=true)
    (large : T<p) (prime : PrimeRay1783Cut.NoFactor p)
    (form : (∃k j:Nat,0<k ∧ p+1=2^k*257^j*q) ∨ 2*q*q≤p+1) :
    T<lower T rows q ∧ lower T rows q≤p := by
  unfold lower
  cases h : (pairs rows).lookup q with
  | none => exact ⟨Nat.lt_succ_self T,Nat.succ_le_of_lt large⟩
  | some v =>
    obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have mem : (q,v)∈pairs rows := by rw [eq]; simp
    obtain ⟨r,hr,eqr⟩ := List.mem_map.mp mem
    have qeq : r.q=q := congrArg Prod.fst eqr
    have veq : r.lower=v := congrArg Prod.snd eqr
    have ok := List.all_eq_true.mp checked r hr
    have lt := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
    change T<v ∧ v≤p
    rw [←veq]
    refine ⟨by omega,?_⟩
    rcases form with ⟨k,j,hk,hs⟩ | hm
    · exact unary ok (qeq ▸ hs) hk large prime
    · exact multi ok (qeq ▸ hm)

theorem rounding (S L : Nat) (hL : 2≤L) :
    2*S ≤ ((2*S+(L-2))/(L-1))*(L-1) := by
  let d := L-1
  have hd : 0<d := by omega
  have rem := Nat.mod_lt (2*S+(L-2)) hd
  have eq := Nat.mod_add_div (2*S+(L-2)) d
  change _ ≤ ((2*S+(L-2))/d)*d
  rw [Nat.mul_comm ((2*S+(L-2))/d) d]
  omega
#print axioms realized
#print axioms rounding
end K19OwnerFloor
