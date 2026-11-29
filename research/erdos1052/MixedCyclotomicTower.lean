import Std

/-! Track the exact mod-11 residue through arbitrarily many fresh-factor
cyclotomic quotients, starting with a prime congruent to -1 modulo 5. -/
namespace MixedCyclotomicTower

abbrev i5 (n : Nat) : Fin 5 := ⟨n%5,Nat.mod_lt _ (by decide)⟩
abbrev i11 (n : Nat) : Fin 11 := ⟨n%11,Nat.mod_lt _ (by decide)⟩
def root (a : Fin 5) := 257^a.val%11
def plus (a : Fin 5) := (root a+1)%11

private theorem base (a : Nat) : (257^a+1)%11=plus (i5 a) := by
  have z := Nat.mod_add_div a 5
  have h : 257^a%11=257^(a%5)%11 := by
    calc
      257^a%11 = (257^(a%5)*((257^5)^(a/5)))%11 := by rw [←Nat.pow_mul,←Nat.pow_add,z]
      _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (257^5),show 257^5%11=1 by decide,Nat.one_pow]; simp
  rw [Nat.add_mod,h]
  rfl

private theorem seedTable : ∀a : Fin 5,∀z : Fin 11,
    z.val*plus a%11=plus (a*4) → z.val=root (a*4) := by decide +kernel

private theorem updateTable : ∀a c q : Fin 5,∀z : Fin 11,
    z.val*root (a*c)%11=root ((a*q)*c) → z.val=root (a*(c*(q-1))) := by decide +kernel

private theorem nontrivial : ∀a c : Fin 5,a≠0 → c≠0 → root (a*c)≠1 := by decide +kernel
private theorem nonzero : ∀c q : Fin 5,c≠0 → q≠1 → c*(q-1)≠0 := by decide +kernel

private theorem product (a q : Nat) : i5 (a*q)=i5 a*i5 q := by
  apply Fin.ext
  exact Nat.mul_mod a q 5

/-- The quotient equation is what the cyclotomic expansion formula gives
when a new prime is introduced into the index. -/
def Quotient (q : Nat) (F G : Nat→Nat) := ∀a,G a*F a=F (a*q)

inductive Tower : (Nat→Nat) → Prop
  | seed {q F} (res : i5 q=4) (eq : Quotient q (fun a=>257^a+1) F) : Tower F
  | step {q F G} (old : Tower F) (moves : i5 q≠1) (eq : Quotient q F G) : Tower G

theorem signature {F : Nat→Nat} (h : Tower F) :
    ∃c : Fin 5,c≠0 ∧ ∀a,F a%11=root (i5 a*c) := by
  induction h with
  | @seed q F res eq =>
    refine ⟨4,by decide,?_⟩
    intro a
    have mul := congrArg (fun v=>v%11) (eq a)
    change (F a*(257^a+1))%11=(257^(a*q)+1)%11 at mul
    rw [Nat.mul_mod,base,base,product,res] at mul
    exact seedTable (i5 a) (i11 (F a)) mul
  | @step q F G old moves eq ih =>
    obtain ⟨c,nz,prev⟩ := ih
    refine ⟨c*(i5 q-1),nonzero c _ nz moves,?_⟩
    intro a
    have mul := congrArg (fun v=>v%11) (eq a)
    change (G a*F a)%11=F (a*q)%11 at mul
    rw [Nat.mul_mod,prev,prev,product] at mul
    exact updateTable (i5 a) c (i5 q) (i11 (G a)) mul

theorem not_one {F a} (h : Tower F) (unit : a%5≠0) : F a%11≠1 := by
  obtain ⟨c,nz,eq⟩ := signature h
  rw [eq]
  exact nontrivial _ c (fun bad=>unit (congrArg Fin.val bad)) nz

#print axioms signature
#print axioms not_one
end MixedCyclotomicTower
