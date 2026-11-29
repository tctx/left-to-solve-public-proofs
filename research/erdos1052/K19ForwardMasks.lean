import JointListKernel

/-! Compute ancestor and conflicting-parent masks from the short child lists.
Each generated bit has a forward induction proof, so no table of large
bitmask literals or point-by-point proofs of their entries is required. -/
namespace K19ForwardMasks
open JointListKernel

structure Row where
  index : Nat
  value : Nat
  kids : List Nat
deriving Inhabited

def write (base : Row → Bool) (m : Nat) (r : Row) : Nat :=
  if base r || r.kids.any m.testBit then m ||| 2^r.index else m

def build (rows : List Row) (base : Row → Bool) : Nat :=
  rows.foldl (write base) 0

theorem bit_sound {rows : List Row} {base : Row → Bool} {P : Nat → Prop}
    (seed : ∀r∈rows,base r=true → P r.index)
    (propagate : ∀r∈rows,∀i∈r.kids,P i → P r.index)
    {i : Nat} (hit : (build rows base).testBit i=true) : P i := by
  have fold (xs : List Row) (sub : ∀r∈xs,r∈rows) (m : Nat)
      (good : ∀j,m.testBit j=true → P j) : ∀j,(xs.foldl (write base) m).testBit j=true → P j := by
    induction xs generalizing m with
    | nil => exact good
    | cons r rs ih =>
      apply ih (fun x hx=>sub x (List.mem_cons_of_mem _ hx))
      intro j h
      have member := sub r List.mem_cons_self
      unfold write at h
      split at h
      next chosen =>
        rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
        rcases h with old|rfl
        · exact good _ old
        · simp only [Bool.or_eq_true] at chosen
          rcases chosen with first|child
          · exact seed r member first
          · obtain ⟨c,hc,bit⟩ := List.any_eq_true.mp child
            exact propagate r member c hc (good c bit)
      next => exact good _ h
  exact fold rows (fun _ h=>h) 0 (by simp) i hit

def above (v : Nat) (r : Row) := r.value==v
def clash (v : Nat) (children : List Nat) (r : Row) :=
  r.value != v && r.kids.any (fun i=>children.contains i)

theorem above_sound {rows : List Row} (name : Nat → Nat) (S : Nat → Prop) (v : Nat)
    (values : ∀r∈rows,name r.index=r.value)
    (closed : ∀r∈rows,S r.value → ∀i∈r.kids,S (name i))
    {i : Nat} (hit : (build rows (above v)).testBit i=true) (represented : S (name i)) : S v := by
  apply bit_sound (P:=fun j=>S (name j) → S v) _ _ hit represented
  · intro r hr mark current
    rwa [values r hr,show r.value=v from beq_iff_eq.mp mark] at current
  · intro r hr c hc useIt current
    exact useIt (closed r hr (values r hr ▸ current) c hc)

theorem clash_sound {rows : List Row} (name : Nat → Nat) (S : Nat → Prop) (v : Nat)
    (children : List Nat) (values : ∀r∈rows,name r.index=r.value)
    (closed : ∀r∈rows,S r.value → ∀i∈r.kids,S (name i))
    (unique : ∀r∈rows,S r.value → ∀c∈r.kids,c∈children → r.value=v)
    {i : Nat} (hit : (build rows (clash v children)).testBit i=true) : ¬S (name i) := by
  apply bit_sound (P:=fun j=>¬S (name j)) _ _ hit
  · intro r hr mark current
    change (_ && _) = true at mark
    simp only [Bool.and_eq_true] at mark
    obtain ⟨ne,common⟩ := mark
    obtain ⟨c,hc,hv⟩ := List.any_eq_true.mp common
    exact (bne_iff_ne.mp ne) (unique r hr (values r hr ▸ current) c hc (List.contains_iff_mem.mp hv))
  · intro r hr c hc no current
    exact no (closed r hr (values r hr ▸ current) c hc)

#print axioms above_sound
#print axioms clash_sound
end K19ForwardMasks
