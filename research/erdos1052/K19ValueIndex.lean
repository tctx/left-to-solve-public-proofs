import K19MemoSearch
namespace K19Middle.ValueIndex
open JointListKernel Bits Eager
abbrev Table := Std.HashMap Nat (List Nat)
def indices (m : Table) (v : Nat) := m[v]?.getD []
def build : List Label→Table
  | [] => ∅
  | l::ls => let m:=build ls; m.insert l.value (l.index::indices m l.value)

theorem lookup (ls : List Label) (v : Nat) :
    indices (build ls) v=((ls.filter (fun l=>l.value==v)).map Label.index) := by
  induction ls with
  | nil => simp [build,indices]
  | cons l ls ih =>
    by_cases h : l.value=v
    · subst v; simp [build,indices]; exact ih
    · have ne : (l.value==v)=false := beq_eq_false_iff_ne.mpr h
      simp [build,indices,ne,Std.HashMap.getElem?_insert,←ih]

def collisionAt (tbl : Table) (required : List Nat) (may : Nat) :=
  required.any fun v=>!(indices tbl v).any (fun i=>may.testBit i)

theorem collision_eq (I : Input) (x : BState) (s : Bool) :
    collisionAt (build I.pool) (x.required s) (x.allowed s)=collision (toState I x) s := by
  unfold collisionAt collision
  apply List.any_congr rfl
  intro v
  rw [lookup]
  simp only [toState,poolOf,List.any_map,List.any_filter]
  simp only [Function.comp_apply,Bool.and_comm]

#print axioms collision_eq
end K19Middle.ValueIndex
