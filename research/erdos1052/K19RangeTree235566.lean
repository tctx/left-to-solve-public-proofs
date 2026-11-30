import K19RangeTree
import K19RangeInventory00
namespace K19RangeTree235566
open K19OuterInteger
set_option maxRecDepth 20000
def w0 : Window := ⟨10000000000000000,153330069739495624028754856185,153330069739495624028754987258,2^96,9999999999999999,9999999999999966⟩
def w1 : Window := ⟨10000000000000000,81876982721671449168379073402,81876982721671449168379204475,2^96,9999999999999999,9999999999999966⟩
def trace0 : K19RangeTree.Trace := (.ordinary (.split 139055800063 .low .high))
theorem row0 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory00.core0
    (K19RangeInventory00.shallow0 ++ K19RangeInventory00.outer0) trace0=true := by decide +kernel
#print axioms row0
def trace1 : K19RangeTree.Trace := (.ordinary .low)
theorem row1 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory00.core1
    (K19RangeInventory00.shallow1 ++ K19RangeInventory00.outer1) trace1=true := by decide +kernel
#print axioms row1
def trace2 : K19RangeTree.Trace := (.ordinary .low)
theorem row2 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory00.core2
    (K19RangeInventory00.shallow2 ++ K19RangeInventory00.outer2) trace2=true := by decide +kernel
#print axioms row2
def trace3 : K19RangeTree.Trace := (.ordinary (.split 553873908607 (.split 1112442173377 (.split 4448299828507 (.split 8864946716671 (.split 17660766025663 (.split 17723965075423 .low (.split 17729893433341 .low (.split 35184094183423 .low (.split 35598166390783 .low (.split 35737357524991 .low .high))))) (.split 17723965075423 (.split 17729893433341 .low (.split 35184094183423 .low (.clash 1073733343 35184094183423 17660766025663))) (.split 17729893433341 (.split 35184094183423 .low (.clash 1073733343 35184094183423 17660766025663)) (.split 35184094183423 (.split 35598166390783 (.split 35737357524991 .low .high) .high) (.clash 1073733343 35184094183423 17660766025663))))) (.split 17660766025663 (.split 17723965075423 (.split 17729893433341 (.split 35184094183423 .low (.split 35598166390783 .low (.split 35737357524991 .low .high))) (.split 35184094183423 (.split 35598166390783 (.split 35737357524991 .low .high) .high) .high)) (.split 17729893433341 (.split 35184094183423 (.split 35598166390783 (.split 35737357524991 .low .high) .high) .high) .high)) (.split 17723965075423 (.split 17729893433341 (.split 35184094183423 (.split 35598166390783 (.split 35737357524991 .low .high) .high) (.clash 1073733343 35184094183423 17660766025663)) .high) .high))) (.clash 4327139911 4448299828507 138468477151)) (.clash 2113567 1112442173377 139055800063)) (.clash 4327139911 553873908607 138468477151)))
theorem row3 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory00.core3
    (K19RangeInventory00.shallow3 ++ K19RangeInventory00.outer3) trace3=true := by decide +kernel
#print axioms row3
def trace4 : K19RangeTree.Trace := (.ordinary (.split 2224893721597 .low (.split 8545877614591 .low (.clash 1043197951 8545877614591 133529337727))))
theorem row4 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory00.core4
    (K19RangeInventory00.shallow4 ++ K19RangeInventory00.outer4) trace4=true := by decide +kernel
#print axioms row4
def trace5 : K19RangeTree.Trace := (.ordinary .low)
theorem row5 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory00.core5
    (K19RangeInventory00.shallow5 ++ K19RangeInventory00.outer5) trace5=true := by decide +kernel
#print axioms row5
end K19RangeTree235566
