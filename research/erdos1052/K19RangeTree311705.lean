import K19RangeTree
import K19RangeInventory06
import K19RangeInventory07
namespace K19RangeTree311705
open K19OuterInteger
set_option maxRecDepth 20000
def w0 : Window := ⟨10000000000000000,91015977114925592449947260283,91015977114925592449947391356,2^96,9999999999999999,9999999999999966⟩
def w1 : Window := ⟨10000000000000000,137934062444016918944515632434,137934062444016918944515763507,2^96,9999999999999999,9999999999999966⟩
def trace36 : K19RangeTree.Trace := (.ordinary .low)
theorem row36 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory06.core36
    (K19RangeInventory06.shallow36 ++ K19RangeInventory06.outer36) trace36=true := by decide +kernel
#print axioms row36
def trace37 : K19RangeTree.Trace := (.ordinary .low)
theorem row37 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory06.core37
    (K19RangeInventory06.shallow37 ++ K19RangeInventory06.outer37) trace37=true := by decide +kernel
#print axioms row37
def trace38 : K19RangeTree.Trace := (.ordinary .low)
theorem row38 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory06.core38
    (K19RangeInventory06.shallow38 ++ K19RangeInventory06.outer38) trace38=true := by decide +kernel
#print axioms row38
def trace39 : K19RangeTree.Trace := (.ordinary .low)
theorem row39 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory06.core39
    (K19RangeInventory06.shallow39 ++ K19RangeInventory06.outer39) trace39=true := by decide +kernel
#print axioms row39
def trace40 : K19RangeTree.Trace := (.ordinary .low)
theorem row40 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory06.core40
    (K19RangeInventory06.shallow40 ++ K19RangeInventory06.outer40) trace40=true := by decide +kernel
#print axioms row40
def trace41 : K19RangeTree.Trace := (.ordinary .low)
theorem row41 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory06.core41
    (K19RangeInventory06.shallow41 ++ K19RangeInventory06.outer41) trace41=true := by decide +kernel
#print axioms row41
def trace42 : K19RangeTree.Trace := (.ordinary (.split 2224893721597 .low (.clash 16842751 2224893721597 1108118273791)))
theorem row42 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory07.core42
    (K19RangeInventory07.shallow42 ++ K19RangeInventory07.outer42) trace42=true := by decide +kernel
#print axioms row42
def trace43 : K19RangeTree.Trace := (.ordinary .low)
theorem row43 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory07.core43
    (K19RangeInventory07.shallow43 ++ K19RangeInventory07.outer43) trace43=true := by decide +kernel
#print axioms row43
def trace44 : K19RangeTree.Trace := (.ordinary .low)
theorem row44 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory07.core44
    (K19RangeInventory07.shallow44 ++ K19RangeInventory07.outer44) trace44=true := by decide +kernel
#print axioms row44
def trace45 : K19RangeTree.Trace := (.ordinary (.split 1108118273791 .low (.split 2224893721597 (.split 8864946190327 (.split 8864946716671 (.split 17729893433341 (.split 35321808945151 (.split 35737357524991 .low .high) (.clash 16842751 35321808945151 1108118273791)) .high) .high) .high) (.clash 16842751 2224893721597 1108118273791))))
theorem row45 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory07.core45
    (K19RangeInventory07.shallow45 ++ K19RangeInventory07.outer45) trace45=true := by decide +kernel
#print axioms row45
def trace46 : K19RangeTree.Trace := (.ordinary (.split 1108118273791 .low (.clash 16842751 1108118273791 551903264767)))
theorem row46 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory07.core46
    (K19RangeInventory07.shallow46 ++ K19RangeInventory07.outer46) trace46=true := by decide +kernel
#print axioms row46
def trace47 : K19RangeTree.Trace := (.ordinary (.split 1107978319873 (.split 1929466860031 (.split 2207596314493 .low .high) (.clash 1783 1929466860031 482366715007)) (.clash 262111 1107978319873 549686607871)))
theorem row47 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory07.core47
    (K19RangeInventory07.shallow47 ++ K19RangeInventory07.outer47) trace47=true := by decide +kernel
#print axioms row47
end K19RangeTree311705
