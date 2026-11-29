import K19MassCoefficient
namespace K19Coefficient
open JointListKernel
inductive Shape where
  | nil
  | tip (l : Label)
  | fork (left right : Shape)

inductive Tree where
  | nil
  | tip (l : Label) (c : Nat)
  | fork (mask c : Nat) (left right : Tree)

def mask : Tree→Nat
  | .nil => 0
  | .tip l _ => 2^l.index
  | .fork m _ _ _ => m
def total : Tree→Nat
  | .nil => scale
  | .tip _ c | .fork _ c _ _ => c

def annotate (t : Nat) : Shape→Tree
  | .nil => .nil
  | .tip l => .tip l (rowCoeff t l.value)
  | .fork l r =>
    let a:=annotate t l
    let b:=annotate t r
    .fork (mask a ||| mask b) (join (total a) (total b)) a b

def items : Shape→List Label
  | .nil => []
  | .tip l => [l]
  | .fork l r => items l ++ items r

def query (m : Nat) : Tree→Nat
  | .nil => scale
  | .tip l c => if m.testBit l.index then c else scale
  | .fork bits c a b =>
    if m &&& bits=0 then scale else if m &&& bits=bits then c else join (query m a) (query m b)

def Valid (t : Nat) (xs : List Label) (c : Nat) := ∀ n,scale≤n →
    scale≤upperN t n xs ∧ upperN t n xs*scale≤n*c

private theorem nilValid (t : Nat) : Valid t [] scale := fun _ h=>⟨h,Nat.le_refl _⟩
private theorem tipValid (t : Nat) (ht : 2≤t) (l : Label) : Valid t [l] (rowCoeff t l.value) := by
  intro n hn
  have p : 0<max 1 l.value := by omega
  exact ⟨Nat.le_trans hn (Nat.le_trans (grows n _ _ p (by omega)) (grows _ _ _ (by omega) (by omega))),
    row_bound t l.value n ht hn⟩

private theorem upperAppend (t base : Nat) (xs ys : List Label) :
    upperN t base (xs++ys)=upperN t (upperN t base ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,upperN,ih]

theorem joined {t a b xs ys} (ha : Valid t xs a) (hb : Valid t ys b) : Valid t (xs++ys) (join a b) := by
  intro n hn
  have right := hb n hn
  have left := ha _ right.1
  rw [upperAppend]
  exact ⟨left.1,combine left.2 right.2⟩

theorem full (t : Nat) (ht : 2≤t) (s : Shape) : Valid t (items s) (total (annotate t s)) := by
  induction s with
  | nil => exact nilValid t
  | tip l => exact tipValid t ht l
  | fork l r il ir => exact joined il ir

private theorem bit (t : Nat) (s : Shape) {l : Label} (h : l∈items s) :
    (mask (annotate t s)).testBit l.index=true := by
  induction s with
  | nil => contradiction
  | tip x =>
    change l∈[x] at h
    obtain rfl := List.mem_singleton.mp h
    simp [mask,annotate]
  | fork a b ia ib =>
    change (mask (annotate t a) ||| mask (annotate t b)).testBit l.index=true
    rcases List.mem_append.mp h with h|h
    · simp only [Nat.testBit_or,ia h,Bool.true_or]
    · simp only [Nat.testBit_or,ib h,Bool.or_true]

theorem correct (t : Nat) (ht : 2≤t) (s : Shape) (m : Nat) :
    Valid t ((items s).filter (fun l=>m.testBit l.index)) (query m (annotate t s)) := by
  induction s with
  | nil => exact nilValid t
  | tip l =>
    cases yes : m.testBit l.index
    · simpa only [items,List.filter_cons,yes,List.filter_nil,annotate,query,Bool.false_eq_true,if_false] using nilValid t
    · simpa only [items,List.filter_cons,yes,List.filter_nil,annotate,query,if_true] using tipValid t ht l
  | fork a b ia ib =>
    let u := mask (annotate t (.fork a b))
    change Valid t _ (if m &&& u=0 then _ else if m &&& u=u then _ else _)
    split
    next z =>
      have off : ∀l∈items (.fork a b),m.testBit l.index=false := by
        intro l h
        have e:=congrArg (fun k : Nat=>k.testBit l.index) z
        simpa only [Nat.testBit_and,show u.testBit l.index=true from bit t _ h,Bool.and_true,Nat.zero_testBit] using e
      rw [List.filter_eq_nil_iff.mpr (fun l hl=>by simp [off l hl])]
      exact nilValid t
    next =>
      split
      next eq =>
        have on : ∀l∈items (.fork a b),m.testBit l.index=true := by
          intro l h
          have e:=congrArg (fun k : Nat=>k.testBit l.index) eq
          simpa only [Nat.testBit_and,show u.testBit l.index=true from bit t _ h,Bool.and_true] using e
        rw [List.filter_eq_self.mpr on]
        exact full t ht (.fork a b)
      next =>
        simpa only [items,List.filter_append] using joined ia ib
#print axioms correct
end K19Coefficient
