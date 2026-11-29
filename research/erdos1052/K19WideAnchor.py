"""Emit small Lean integer inequalities for the wide 257 endpoint certificate."""
from pathlib import Path
from math import gcd

A=2339567354491264741570633
B=292240454210014903803228
D=2**76
MAX=2**74
assert gcd(A,B)==1 and MAX<B and B<=2**78 and MAX*4<=D
n=k=0
lo=hi=1
lines=['import K19AnchorBits', '', '/-! Binary endpoint anchor for all positive indices through 2^74. -/',
       'namespace K19WideAnchor','open K19AnchorBits',
       'private theorem row0 : Bounds 0 0 1 1 := by unfold Bounds; decide']
for i,c in enumerate(bin(B)[2:],1):
    b=int(c)
    n=2*n+b
    low,high=lo*lo*257**b,hi*hi*257**b
    t=max(0,high.bit_length()-224)
    lo,hi=low>>t,(high+(1<<t)-1)>>t
    k=2*k+t
    lines += [f'private theorem row{i} : Bounds {n} {k} {lo} {hi} :=',
              f'  step row{i-1} {b} {t} {lo} {hi} (by decide) (by decide)']
assert n==B and k<A and 1<<(A-k)<=lo and D*hi<=(D+1)*(1<<(A-k))
lines += [f'''
theorem anchor : 2^{A} ≤ (257:Nat)^{B} ∧ {D}*257^{B} ≤ {D+1}*2^{A} := by
  have bounds := row{i}
  change _ ∧ _ at bounds
  have lo : 2^{A-k} ≤ {lo} := by decide
  have hi : {D}*{hi} ≤ {D+1}*2^{A-k} := by decide
  have power (x : Nat) : x^({A}:Nat)=x^{A-k}*x^{k} := Nat.pow_add x {A-k} {k}
  rw [power]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ lo) bounds.1,
    Nat.le_trans (Nat.mul_le_mul_left {D} bounds.2) (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (2^{k}) hi)⟩
#print axioms anchor
end K19WideAnchor''']
Path('K19WideAnchor.lean').write_text('\n'.join(lines)+'\n')
