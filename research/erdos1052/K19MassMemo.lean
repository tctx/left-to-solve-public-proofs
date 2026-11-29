import K19EagerShape
import Std.Data.HashMap.Lemmas

/-! Reuse the fixed-point upper product when search branches have the same
allowed mask. Cache correctness holds for every mask, including unseen ones. -/
namespace K19Middle.Memo
open Bits Shape Eager JointListKernel

abbrev Cache := Std.HashMap Nat Nat
def bound (I : Input) (mask : Nat) := upperN I.cutoff (bump scale I.capN I.capD) (poolOf I mask)
def Good (I : Input) (m : Cache) := ∀k v,m[k]?=some v → v=bound I k

def fetch (I : Input) (k : Nat) (m : Cache) : Nat × Cache :=
  match m[k]? with
  | some v => (v,m)
  | none => let v := bound I k; (v,m.insert k v)

theorem fetch_sound (I : Input) (k : Nat) {m : Cache} (ok : Good I m) :
    (fetch I k m).1=bound I k ∧ Good I (fetch I k m).2 := by
  unfold fetch
  split
  next v h => exact ⟨ok _ _ h,ok⟩
  next =>
    refine ⟨rfl,?_⟩
    intro p v h
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    next eq => exact (Option.some.inj h).symm.trans (congrArg (bound I) (beq_iff_eq.mp eq))
    next => exact ok _ _ h

def measureLeaf (I : Input) (t : Keys) (x : Snapshot) (m : Cache) : Bool × Cache :=
  let st := toState I x.toBits
  if collision st false || collision st true then (true,m) else
    let a := fetch I x.may0 m
    let b := fetch I x.may1 a.2
    (t.reject ⟨productPair x.must0,productPair x.must1,a.1,b.1⟩,b.2)

theorem leaf_sound (I : Input) (t : Keys) (x : Snapshot) {m : Cache} (ok : Good I m) :
    (measureLeaf I t x m).1 = terminal I t x.toBits ∧ Good I (measureLeaf I t x m).2 := by
  cases h : collision (toState I x.toBits) false || collision (toState I x.toBits) true with
  | true => simpa [measureLeaf,terminal,h] using ok
  | false =>
    have a := fetch_sound I x.may0 ok
    have b := fetch_sound I x.may1 a.2
    simp only [measureLeaf,terminal,h,Bool.false_or,Bool.false_eq_true,if_false]
    exact ⟨by rw [a.1,b.1]; rfl,b.2⟩

#print axioms leaf_sound
end K19Middle.Memo
