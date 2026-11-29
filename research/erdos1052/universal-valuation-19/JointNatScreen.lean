import Std

/-! Integer-only mandatory-mass certificates. -/
namespace JointNatScreen
structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
def block (j : Nat) : Nat :=
  if j≤177 then 0 else if j≤355 then 1 else if j≤533 then 2 else
  if j≤711 then 3 else if j≤888 then 4 else 5
def keep (rows : List Row) (j : Nat) : Bool :=
  let x : Nat := 257^j
  let y : Nat := 2^(8*j+block j)
  let scale : Nat := 68719476736
  rows.any fun z => decide (z.a*y*scale < z.b*(x*scale+y) ∧ z.c*x*scale < z.d*(2*y*scale+x))

def rows3967 : List Row := [⟨1073741824,536977087,1,1⟩, ⟨262144,135361,4096,3967⟩, ⟨4194304,2407969,256,223⟩, ⟨1024,607,1048576,884641⟩, ⟨1048576,884641,1024,607⟩, ⟨256,223,4194304,2407969⟩, ⟨4096,3967,262144,135361⟩, ⟨1,1,1073741824,536977087⟩]
def rem3967 : List Nat := [391, 577, 889]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table3967 : (List.range 1025).all (fun n => n == 0 || !(keep rows3967 n) || rem3967.contains n) = true := by
  decide +kernel
#print axioms table3967

def rows4111 : List Row := [⟨34493956096,17250541201,1,1⟩, ⟨8388608,4196191,4112,4111⟩, ⟨1077936128,556469071,32,31⟩, ⟨262144,135361,131584,127441⟩, ⟨134742016,77356687,256,223⟩, ⟨32768,18817,1052672,916753⟩, ⟨4210688,2495377,8192,6913⟩, ⟨1024,607,33685504,28419343⟩, ⟨33685504,28419343,1024,607⟩, ⟨8192,6913,4210688,2495377⟩, ⟨1052672,916753,32768,18817⟩, ⟨256,223,134742016,77356687⟩, ⟨131584,127441,262144,135361⟩, ⟨32,31,1077936128,556469071⟩, ⟨4112,4111,8388608,4196191⟩, ⟨1,1,34493956096,17250541201⟩]
def rem4111 : List Nat := [186, 312, 391, 577, 703, 889]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table4111 : (List.range 1025).all (fun n => n == 0 || !(keep rows4111 n) || rem4111.contains n) = true := by
  decide +kernel
#print axioms table4111

def rows1783 : List Row := [⟨275951648768,138014931877,1,1⟩, ⟨67108864,33572107,4112,4111⟩, ⟨269484032,139268347,1024,991⟩, ⟨65536,33877,4210688,4074001⟩, ⟨134742016,77406019,2048,1783⟩, ⟨32768,18829,8421376,7329913⟩, ⟨131584,78109,2097152,1766953⟩, ⟨32,19,8623489024,7263943783⟩, ⟨8623489024,7263943783,32,19⟩, ⟨2097152,1766953,131584,78109⟩, ⟨8421376,7329913,32768,18829⟩, ⟨2048,1783,134742016,77406019⟩, ⟨4210688,4074001,65536,33877⟩, ⟨1024,991,269484032,139268347⟩, ⟨4112,4111,67108864,33572107⟩, ⟨1,1,275951648768,138014931877⟩]
def rem1783 : List Nat := [44, 320, 364, 569, 845, 889, 933]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table1783 : (List.range 1025).all (fun n => n == 0 || !(keep rows1783 n) || rem1783.contains n) = true := by
  decide +kernel
#print axioms table1783
end JointNatScreen
