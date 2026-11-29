import K19Middle8Partition
import K19LiteralKeys
import K19MiddleKeyTree
import K19FineNumbers
namespace K19Middle.DirectRemaining
open K19FineTransport
def placed (d : Nat) :=
  let k := KeyTree.key d
  LiteralKeys.keys11.has k || LiteralKeys.keys13.has k || boxes.any (fun z=>z.1==d)

def pieces (fuel : Nat) (xs : List Nat) : Bool :=
  match fuel with
  | 0 => xs.isEmpty
  | n+1 => (xs.take 32).all placed && pieces n (xs.drop 32)

theorem covers {n : Nat} {xs : List Nat} (h : pieces n xs=true) :
    ∀d∈xs, ((LiteralKeys.keys11.has (KeyTree.key d)=true ∨ LiteralKeys.keys13.has (KeyTree.key d)=true) ∨
    ∃z∈boxes,z.1=d) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => contradiction
  | succ n ih =>
    obtain ⟨pre,post⟩ := Bool.and_eq_true_iff.mp h
    intro d mem
    rw [←List.take_append_drop 32 xs,List.mem_append] at mem
    rcases mem with first|rest
    · have eq := List.all_eq_true.mp pre d first
      simpa only [placed,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] using eq
    · exact ih post d rest
end K19Middle.DirectRemaining
