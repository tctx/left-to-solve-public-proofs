import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace FibreByteTable

private def modulus : ℕ := 3*5*7*11*13

def good (r : ℕ) : Bool := r%3==1 && Nat.gcd r modulus==1

def pathWeights : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, w => [w]
  | fuel+1, s, r, w => w :: (List.range (9-s)).flatMap fun b =>
      let parent := (2^b*r+modulus-1)%modulus
      if b%2==1 && good parent
      then pathWeights fuel (s+b) parent (w+2^(8-(s+b)))
      else []

def choices (v s : ℕ) : List ℕ :=
  let leaf := (2^s*(256^v%modulus)+modulus-1)%modulus
  if good leaf then 0 :: pathWeights 8 s leaf (2^(8-s)) else [0]

def possibleV : List ℕ := [2,5,8,11,14]

theorem period : 256^15%modulus=1 := by decide +kernel

theorem entire_table : (possibleV.all fun v =>
    ((choices v 1).all fun x => [0,128,129,132,192,194,195,200,224,228,230,240,242,243].contains x) &&
    ((choices v 3).all fun x => [0,32,33,48].contains x))=true := by decide +kernel

theorem byte_gap : (possibleV.all fun v => (choices v 1).all fun x =>
    (choices v 3).all fun y => decide (x+y≤248 ∨ 256≤x+y))=true := by decide +kernel

#print axioms entire_table
#print axioms byte_gap
end FibreByteTable

namespace FibreByteTable

def residueStep (r b : ℕ) := (2^b*r+modulus-1)%modulus

def valid : ℕ → List ℕ → Prop
  | r, [] => good r = true
  | r, b::bs => good r = true ∧ b%2=1 ∧ valid (residueStep r b) bs

def leafResidue (v s : ℕ) := (2^s*(256^v%modulus)+modulus-1)%modulus

def lawful (v s : ℕ) : Option (List ℕ) → Prop
  | none => True
  | some bs => valid (leafResidue v s) bs

def delta (s : ℕ) : ℚ := (1/2)^s

private theorem dpos (s : ℕ) : 0 < delta s := by unfold delta; positivity
private theorem dadd (s b : ℕ) : delta (s+b) = delta s * delta b := pow_add _ _ _
private theorem dstep {s b : ℕ} (h : 0<b) : 2*delta (s+b) ≤ delta s := by
  have db : delta b ≤ 1/2 := by
    simpa only [delta,pow_one] using (pow_le_pow_of_le_one (a:=(1/2:ℚ)) (by norm_num) (by norm_num) (show 1≤b from h))
  rw [dadd]
  nlinarith [mul_le_mul_of_nonneg_left db (dpos s).le]

def pathMass (s : ℕ) : List ℕ → ℚ
  | [] => delta s
  | b::bs => delta s + pathMass (s+b) bs

def pathByte (s : ℕ) : List ℕ → ℕ
  | [] => if s≤8 then 2^(8-s) else 0
  | b::bs => if s≤8 then 2^(8-s) + pathByte (s+b) bs else 0

private theorem valid_good {bs : List ℕ} {r} (h : valid r bs) : good r=true := by
  cases bs with
  | nil => exact h
  | cons b bs => exact h.1

private theorem mass_bound {bs : List ℕ} {s r : ℕ} (h : valid r bs) :
    pathMass s bs ≤ 2*delta s := by
  induction bs generalizing s r with
  | nil => simp only [pathMass]; linarith [dpos s]
  | cons b bs ih =>
    obtain ⟨_,odd,rest⟩ := h
    have st := dstep (s:=s) (b:=b) (by omega)
    simp only [pathMass]
    linarith [ih (s:=s+b) rest]

private theorem exact_d {s : ℕ} (h : s≤8) : 256*delta s = (2^(8-s) : ℕ) := by
  interval_cases s <;> norm_num [delta]

private theorem clip_bounds {bs : List ℕ} {s r : ℕ} (h : valid r bs) :
    (pathByte s bs : ℚ) ≤ 256*pathMass s bs ∧
    256*pathMass s bs ≤ (pathByte s bs : ℚ)+1 := by
  by_cases hs : 8<s
  · have z : pathByte s bs=0 := by cases bs <;> simp [pathByte, Nat.not_le.mpr hs]
    have tiny : delta s ≤ (1/2 : ℚ)^9 := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    have posmass (t : ℕ) (ys : List ℕ) : 0≤pathMass t ys := by
      induction ys generalizing t with
      | nil => exact (dpos t).le
      | cons b bs ih => exact add_nonneg (dpos t).le (ih _)
    rw [z]
    norm_num at tiny ⊢
    constructor <;> linarith [mass_bound (s:=s) h,posmass s bs]
  · have hs' : s≤8 := by omega
    induction bs generalizing s r with
    | nil => simp [pathByte,pathMass,hs',exact_d hs']
    | cons b bs ih =>
      obtain ⟨_,odd,rest⟩ := h
      -- The induction hypothesis inside this branch only covers small s.
      by_cases next : s+b≤8
      · obtain ⟨l,u⟩ := ih (s:=s+b) rest (by omega) next
        simp only [pathByte,if_pos hs',pathMass,Nat.cast_add]
        constructor <;> linarith [exact_d hs']
      · have zero : pathByte (s+b) bs=0 := by cases bs <;> simp [pathByte,next]
        have tiny : delta (s+b) ≤ (1/2 : ℚ)^9 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have posmass (t : ℕ) (ys : List ℕ) : 0≤pathMass t ys := by
          induction ys generalizing t with
          | nil => exact (dpos t).le
          | cons b bs ih => exact add_nonneg (dpos t).le (ih _)
        simp only [pathByte,if_pos hs',zero,Nat.add_zero,pathMass]
        norm_num at tiny
        constructor <;> linarith [exact_d hs',mass_bound (s:=s+b) rest,posmass (s+b) bs]

private theorem byte_mem {bs : List ℕ} {s r : ℕ} (h : valid r bs)
    (hs : s≤8) (fuel w : ℕ) (enough : 8-s≤fuel) :
    w + pathByte s bs - 2^(8-s) ∈ pathWeights fuel s r w := by
  induction bs generalizing s r fuel w with
  | nil =>
    have eq : w + pathByte s [] - 2^(8-s)=w := by simp [pathByte,hs]
    rw [eq]; cases fuel <;> simp [pathWeights]
  | cons b bs ih =>
    obtain ⟨_,odd,rest⟩ := h
    by_cases next : s+b≤8
    · have bp : 0<b := by omega
      obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel≠0)
      have mem := ih rest next f (w+2^(8-(s+b))) (by omega)
      have eq1 : w + pathByte s (b::bs) - 2^(8-s) = w+pathByte (s+b) bs := by
        simp only [pathByte,if_pos hs]; omega
      have eq2 : w+2^(8-(s+b))+pathByte (s+b) bs-2^(8-(s+b)) = w+pathByte (s+b) bs := by omega
      rw [eq2] at mem
      rw [eq1]
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
      have gg := valid_good rest
      unfold residueStep at gg
      simpa [residueStep,odd,gg] using mem
    · have z : pathByte (s+b) bs=0 := by cases bs <;> simp [pathByte,next]
      have eq : w + pathByte s (b::bs) - 2^(8-s)=w := by simp [pathByte,hs,z]
      rw [eq]; cases fuel <;> simp [pathWeights]

def mass (s : ℕ) : Option (List ℕ) → ℚ
  | none => 0
  | some bs => pathMass s bs

def byte (s : ℕ) : Option (List ℕ) → ℕ
  | none => 0
  | some bs => pathByte s bs

private theorem choices_eq (v s : ℕ) : choices v s =
    (if good (leafResidue v s) then 0 :: pathWeights 8 s (leafResidue v s) (2^(8-s)) else [0]) := rfl

private theorem actual_byte {v s : ℕ} {p : Option (List ℕ)} (hs : s≤8)
    (h : lawful v s p) : byte s p ∈ choices v s := by
  cases p with
  | none => rw [choices_eq]; split <;> simp [byte]
  | some bs =>
    change valid (leafResidue v s) bs at h
    have g := valid_good h
    have mem := byte_mem h hs 8 (2^(8-s)) (by omega)
    have eq : 2^(8-s)+pathByte s bs-2^(8-s)=pathByte s bs := by omega
    rw [eq] at mem
    rw [choices_eq,if_pos g]
    exact List.mem_cons_of_mem _ mem

private theorem actual_bounds {v s : ℕ} {p : Option (List ℕ)} (h : lawful v s p) :
    (byte s p : ℚ) ≤ 256*mass s p ∧ 256*mass s p ≤ (byte s p : ℚ)+1 := by
  cases p with
  | none => norm_num [mass,byte]
  | some bs => exact clip_bounds h

private theorem actual_mass_bound {v s : ℕ} {p : Option (List ℕ)} (h : lawful v s p) :
    mass s p ≤ 2*delta s := by
  cases p with
  | none => dsimp [mass]; linarith [dpos s]
  | some bs => exact mass_bound h

def later (p : ℕ → Option (List ℕ)) (s : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => mass s (p s) + later p (s+2) n

private theorem later_bounds (v : ℕ) (p : ℕ → Option (List ℕ)) (ok : ∀s, lawful v s (p s))
    (s n : ℕ) : 0 ≤ later p s n ∧ later p s n ≤ (8/3)*delta s := by
  induction n generalizing s with
  | zero => simp only [later]; constructor <;> linarith [dpos s]
  | succ n ih =>
    obtain ⟨l,u⟩ := ih (s+2)
    rw [dadd] at u
    norm_num [delta] at u
    have ll := (actual_bounds (ok s)).1
    have nn : (0:ℚ) ≤ byte s (p s) := by positivity
    have mb := actual_mass_bound (ok s)
    unfold delta at *
    simp only [later]
    constructor <;> linarith

/-- Any finite collection of distinct odd-offset pre-merge paths with the
correct residues, odd increments and no offset-five leaf obeys a uniform
dyadic mass gap below one. A path can be absent or can stop at any depth. -/
theorem finite_premerge_gap (v : ℕ) (hv : v∈possibleV) (p : ℕ → Option (List ℕ))
    (ok : ∀s, lawful v s (p s)) (n : ℕ)
    (below : mass 1 (p 1)+mass 3 (p 3)+later p 7 n < 1) :
    mass 1 (p 1)+mass 3 (p 3)+later p 7 n ≤ 383/384 := by
  have tab := List.all_eq_true.mp byte_gap v hv
  have row := List.all_eq_true.mp tab (byte 1 (p 1)) (actual_byte (by decide) (ok 1))
  have gap := of_decide_eq_true (List.all_eq_true.mp row (byte 3 (p 3)) (actual_byte (by decide) (ok 3)))
  obtain ⟨l1,u1⟩ := actual_bounds (ok 1)
  obtain ⟨l3,u3⟩ := actual_bounds (ok 3)
  obtain ⟨ltail,utail⟩ := later_bounds v p ok 7 n
  norm_num [delta] at utail
  rcases gap with low | high
  · have low' : (byte 1 (p 1) : ℚ)+byte 3 (p 3)≤248 := by exact_mod_cast low
    linarith
  · have high' : (256:ℚ)≤(byte 1 (p 1) : ℚ)+byte 3 (p 3) := by exact_mod_cast high
    linarith

#print axioms finite_premerge_gap
end FibreByteTable

namespace FibreByteTable

/-- Explicit integer values of the prime vertices, propagated upward along
the path from its leaf. Each increment is an actual local dyadic exponent. -/
def integerPath (q : ℕ) : List ℕ → Prop
  | [] => q.Prime ∧ modulus<q ∧ q%3=1
  | b::bs => (q.Prime ∧ modulus<q ∧ q%3=1) ∧ b%2=1 ∧ integerPath (2^b*q-1) bs

private theorem prime_good {q : ℕ} (ok : q.Prime ∧ modulus<q ∧ q%3=1) :
    good (q%modulus)=true := by
  obtain ⟨pr,large,rem⟩ := ok
  have co := pr.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd (by decide : 0<modulus) h).not_gt large)
  have g : Nat.gcd (q%modulus) modulus = 1 := by
    rw [←Nat.gcd_rec modulus q,Nat.gcd_comm]
    exact co
  simp [good,Nat.mod_mod_of_dvd q (by decide : 3∣modulus),rem,g]

private theorem step_eq {q : ℕ} (b : ℕ) (pos : 0<q) :
    (2^b*q-1)%modulus = residueStep (q%modulus) b := by
  have inmod : q ≡ q%modulus [MOD modulus] := by simp [Nat.ModEq]
  have mulmod := inmod.mul_left (2^b)
  have addmod : 2^b*(q%modulus) ≡ 2^b*(q%modulus)+modulus [MOD modulus] := by simp
  have pp : 0<2^b*q := Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) pos
  have h := (mulmod.trans addmod).sub_right (a:=1) (by omega) (by unfold modulus; omega)
  exact h

private theorem as_valid {bs : List ℕ} {q : ℕ} (h : integerPath q bs) : valid (q%modulus) bs := by
  induction bs generalizing q with
  | nil => exact prime_good h
  | cons b bs ih =>
    obtain ⟨ok,odd,rest⟩ := h
    exact ⟨prime_good ok,odd,step_eq b ok.1.pos ▸ ih rest⟩

private theorem reduceExponent (v : ℕ) :
    256^v%modulus = 256^(v%15)%modulus := by
  have split := Nat.mod_add_div v 15
  have pp : 256^15 ≡ 1 [MOD modulus] := period
  have h := (pp.pow (v/15)).mul_left (256^(v%15))
  change 256^v ≡ 256^(v%15) [MOD modulus]
  simpa only [←pow_mul,←pow_add,split,one_pow,mul_one] using h

def integerLeaf (v s : ℕ) : Option (List ℕ) → Prop
  | none => True
  | some bs => integerPath (2^s*256^v-1) bs

private theorem as_lawful {v s : ℕ} {p : Option (List ℕ)} (h : integerLeaf v s p) :
    lawful (v%15) s p := by
  cases p with
  | none => trivial
  | some bs =>
    have mem := as_valid h
    change valid (leafResidue (v%15) s) bs
    have eq := step_eq (q:=256^v) s (by positivity)
    rw [reduceExponent] at eq
    change valid (residueStep (256^(v%15)%modulus) s) bs
    rw [←eq]
    exact mem

private theorem no_five : (possibleV.all fun v => !(good (leafResidue v 5)))=true := by decide +kernel

private theorem class_two {v : ℕ} (rem : v%3=2) : v%15∈possibleV := by
  have small := Nat.mod_lt v (by decide : 0<15)
  have same : v%15%3=2 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3∣15),rem]
  simp [possibleV]; omega

/-- Finite paths of actual primes, of any lengths and with arbitrarily many
distinct odd-offset leaves. Their scale is X=256^v with v=2 mod 3.
The sum 'later' walks the leaves at offsets 7,9,..., and missing offsets
are encoded by none. All primes exceed 15015, as ensured by q>X≥2^40. -/
theorem integer_premerge_gap (v : ℕ) (rem : v%3=2) (p : ℕ → Option (List ℕ))
    (ok : ∀s, integerLeaf v s (p s)) (n : ℕ)
    (below : mass 1 (p 1)+mass 3 (p 3)+mass 5 (p 5)+later p 7 n < 1) :
    mass 1 (p 1)+mass 3 (p 3)+mass 5 (p 5)+later p 7 n ≤ 383/384 := by
  have hv := class_two rem
  have hh (s : ℕ) := as_lawful (ok s)
  have absent : p 5=none := by
    cases e : p 5 with
    | none => rfl
    | some bs =>
      have h := hh 5
      rw [e] at h
      have gg := valid_good h
      have ng := List.all_eq_true.mp no_five (v%15) hv
      simp [gg] at ng
  simp only [absent,mass,add_zero] at below ⊢
  exact finite_premerge_gap _ hv p hh n below

#print axioms integer_premerge_gap
end FibreByteTable

namespace FibreByteTable

private theorem no_one : ([1,4,7,10,13].all fun v => !(good (leafResidue v 1)))=true := by decide +kernel

/-- A forest of all odd leaf offsets 1,3,...,2n+5. Extra absent leaves
may be appended to encode any finite set of distinct odd leaf offsets. -/
theorem full_integer_gap (v : ℕ) (rem : v%3≠0) (p : ℕ → Option (List ℕ))
    (ok : ∀s, integerLeaf v s (p s)) (n : ℕ) (below : later p 1 (n+3)<1) :
    later p 1 (n+3) ≤ 383/384 := by
  have hh (s : ℕ) := as_lawful (ok s)
  by_cases two : v%3=2
  · change mass 1 (p 1)+(mass 3 (p 3)+(mass 5 (p 5)+later p 7 n)) < 1 at below
    change mass 1 (p 1)+(mass 3 (p 3)+(mass 5 (p 5)+later p 7 n)) ≤ 383/384
    have bound := integer_premerge_gap v two p ok n (by linarith)
    linarith
  · have three := Nat.mod_lt v (by decide : 0<3)
    have small := Nat.mod_lt v (by decide : 0<15)
    have same : v%15%3=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3∣15)]; omega
    have hv : v%15∈[1,4,7,10,13] := by simp; omega
    have absent : p 1=none := by
      cases e : p 1 with
      | none => rfl
      | some bs =>
        have h := hh 1
        rw [e] at h
        have gg := valid_good h
        have ng := List.all_eq_true.mp no_one (v%15) hv
        simp [gg] at ng
    change mass 1 (p 1)+later p 3 (n+2) ≤ 383/384
    rw [absent]; simp only [mass,zero_add]
    have bound := (later_bounds _ p hh 3 (n+2)).2
    norm_num [delta] at bound
    linarith

theorem incompatible_near_one (v : ℕ) (vbig : 5≤v) (rem : v%3≠0)
    (p : ℕ → Option (List ℕ)) (ok : ∀s, integerLeaf v s (p s)) (n : ℕ)
    (below : later p 1 (n+3)<1) : ¬ (1-12/(256:ℚ)^v ≤ later p 1 (n+3)) := by
  have upper := full_integer_gap v rem p ok n below
  have xp : (0:ℚ)<256^v := by positivity
  have xl : (256:ℚ)^5≤256^v := pow_le_pow_right₀ (by norm_num) vbig
  norm_num at xl
  have small : 12/(256:ℚ)^v < 1/384 := (div_lt_iff₀ xp).mpr (by linarith)
  linarith

#print axioms full_integer_gap
#print axioms incompatible_near_one
end FibreByteTable
