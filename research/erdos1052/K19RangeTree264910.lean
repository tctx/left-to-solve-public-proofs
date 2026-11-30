import K19RangeTree
import K19RangeInventory04
import K19RangeInventory05
namespace K19RangeTree264910
open K19OuterInteger
set_option maxRecDepth 20000
def w0 : Window := ⟨10000000000000000,158382418822557144083871149928,158382418822557144083871281001,2^96,9999999999999999,9999999999999966⟩
def w1 : Window := ⟨10000000000000000,79265132860727383366018816593,79265132860727383366018947666,2^96,9999999999999999,9999999999999966⟩
def trace26 : K19RangeTree.Trace := (.ordinary .low)
theorem row26 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory04.core26
    (K19RangeInventory04.shallow26 ++ K19RangeInventory04.outer26) trace26=true := by decide +kernel
#print axioms row26
def trace27 : K19RangeTree.Trace := (.ordinary .low)
theorem row27 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory04.core27
    (K19RangeInventory04.shallow27 ++ K19RangeInventory04.outer27) trace27=true := by decide +kernel
#print axioms row27
def trace28 : K19RangeTree.Trace := (.ordinary .low)
theorem row28 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory04.core28
    (K19RangeInventory04.shallow28 ++ K19RangeInventory04.outer28) trace28=true := by decide +kernel
#print axioms row28
def trace29 : K19RangeTree.Trace := (.ordinary .low)
theorem row29 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory04.core29
    (K19RangeInventory04.shallow29 ++ K19RangeInventory04.outer29) trace29=true := by decide +kernel
#print axioms row29
def trace30 : K19RangeTree.Trace := (.ordinary .low)
theorem row30 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory05.core30
    (K19RangeInventory05.shallow30 ++ K19RangeInventory05.outer30) trace30=true := by decide +kernel
#print axioms row30
def trace31 : K19RangeTree.Trace := (.ordinary .low)
theorem row31 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory05.core31
    (K19RangeInventory05.shallow31 ++ K19RangeInventory05.outer31) trace31=true := by decide +kernel
#print axioms row31
def trace32 : K19RangeTree.Trace := (.ordinary .low)
theorem row32 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory05.core32
    (K19RangeInventory05.shallow32 ++ K19RangeInventory05.outer32) trace32=true := by decide +kernel
#print axioms row32
def trace33 : K19RangeTree.Trace := (.ordinary .low)
theorem row33 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory05.core33
    (K19RangeInventory05.shallow33 ++ K19RangeInventory05.outer33) trace33=true := by decide +kernel
#print axioms row33
def trace34 : K19RangeTree.Trace := (.ordinary (.split 2224893852667 .low (.split 4415217958903 .low (.split 8829374758783 .low (.split 8864946716671 .low (.split 17656073682943 .low (.split 17729893433341 .low (.split 35586398636287 (.split 35735167869571 .low (.split 35737357524991 .low (.split 70915261988863 .low (.clash 16447 70915261988863 35735167869571)))) (.clash 32887 35586398636287 17656073682943)))))))))
theorem row34 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory05.core34
    (K19RangeInventory05.shallow34 ++ K19RangeInventory05.outer34) trace34=true := by decide +kernel
#print axioms row34
def trace35 : K19RangeTree.Trace := (.ordinary .low)
theorem row35 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory05.core35
    (K19RangeInventory05.shallow35 ++ K19RangeInventory05.outer35) trace35=true := by decide +kernel
#print axioms row35
end K19RangeTree264910
