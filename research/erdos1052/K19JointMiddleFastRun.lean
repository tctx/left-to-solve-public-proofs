import K19JointMiddle8
import K19JointMiddle11
import K19JointMiddle13
import K19EagerShape

open JointListKernel K19Middle
def tryCut (i : Input) (ks : Keys) (p : Shape.Program) (gs : List (List Nat)) : IO Unit := do
  let ok := Eager.cover i ks p gs 0 (Eager.store (Shape.initial i))
  IO.println ok
  (← IO.getStdout).flush

def main : IO Unit := do
  tryCut (Joint8.I 0) Joint8.keys Shape8.program Joint8.groups
  tryCut (Joint11.I 0) Joint11.keys Shape11.program Joint11.groups
  tryCut (Joint13.I 0) Joint13.keys Shape13.program Joint13.groups
