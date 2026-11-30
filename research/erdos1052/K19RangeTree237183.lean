import K19RangeTree
import K19RangeInventory01
import K19RangeInventory02
import K19RangeInventory03
import K19RangeInventory04
import K19RangeInventory12
namespace K19RangeTree237183
open K19OuterInteger
set_option maxRecDepth 20000
def w0 : Window := ⟨10000000000000000,81877371858449300548703006305,81877371858449300548703137378,2^96,9999999999999999,9999999999999966⟩
def w1 : Window := ⟨10000000000000000,153329341011057816977726578693,153329341011057816977726709766,2^96,9999999999999999,9999999999999966⟩
def trace6 : K19RangeTree.Trace := (.ordinary .low)
theorem row6 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory01.core6
    (K19RangeInventory01.shallow6 ++ K19RangeInventory01.outer6) trace6=true := by decide +kernel
#print axioms row6
def trace7 : K19RangeTree.Trace := (.ordinary .low)
theorem row7 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory01.core7
    (K19RangeInventory01.shallow7 ++ K19RangeInventory01.outer7) trace7=true := by decide +kernel
#print axioms row7
def trace8 : K19RangeTree.Trace := (.ordinary .low)
theorem row8 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory01.core8
    (K19RangeInventory01.shallow8 ++ K19RangeInventory01.outer8) trace8=true := by decide +kernel
#print axioms row8
def trace9 : K19RangeTree.Trace := (.ordinary (.split 2282199418117 .low (.clash 4999933 2282199418117 657871184407)))
theorem row9 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory01.core9
    (K19RangeInventory01.shallow9 ++ K19RangeInventory01.outer9) trace9=true := by decide +kernel
#print axioms row9
def trace10 : K19RangeTree.Trace := (.ordinary .low)
theorem row10 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory01.core10
    (K19RangeInventory01.shallow10 ++ K19RangeInventory01.outer10) trace10=true := by decide +kernel
#print axioms row10
def trace11 : K19RangeTree.Trace := (.ordinary (.split 2282199418117 .low (.clash 4999933 2282199418117 657871184407)))
theorem row11 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory01.core11
    (K19RangeInventory01.shallow11 ++ K19RangeInventory01.outer11) trace11=true := by decide +kernel
#print axioms row11
def trace12 : K19RangeTree.Trace := (.ordinary (.split 2282199418117 .low (.clash 228223 2282199418117 60044558407)))
theorem row12 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory02.core12
    (K19RangeInventory02.shallow12 ++ K19RangeInventory02.outer12) trace12=true := by decide +kernel
#print axioms row12
def trace13 : K19RangeTree.Trace := (.ordinary .low)
theorem row13 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory02.core13
    (K19RangeInventory02.shallow13 ++ K19RangeInventory02.outer13) trace13=true := by decide +kernel
#print axioms row13
def trace14 : K19RangeTree.Trace := (.ordinary .low)
theorem row14 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory02.core14
    (K19RangeInventory02.shallow14 ++ K19RangeInventory02.outer14) trace14=true := by decide +kernel
#print axioms row14
def trace15 : K19RangeTree.Trace := (.ordinary .low)
theorem row15 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory02.core15
    (K19RangeInventory02.shallow15 ++ K19RangeInventory02.outer15) trace15=true := by decide +kernel
#print axioms row15
def trace16 : K19RangeTree.Trace := (.ordinary .low)
theorem row16 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory02.core16
    (K19RangeInventory02.shallow16 ++ K19RangeInventory02.outer16) trace16=true := by decide +kernel
#print axioms row16
def trace17 : K19RangeTree.Trace := (.ordinary .low)
theorem row17 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory02.core17
    (K19RangeInventory02.shallow17 ++ K19RangeInventory02.outer17) trace17=true := by decide +kernel
#print axioms row17
def trace18 : K19RangeTree.Trace := (.ordinary .low)
theorem row18 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory03.core18
    (K19RangeInventory03.shallow18 ++ K19RangeInventory03.outer18) trace18=true := by decide +kernel
#print axioms row18
def trace19 : K19RangeTree.Trace := (.ordinary .low)
theorem row19 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory03.core19
    (K19RangeInventory03.shallow19 ++ K19RangeInventory03.outer19) trace19=true := by decide +kernel
#print axioms row19
def trace20 : K19RangeTree.Trace := (.ordinary .low)
theorem row20 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory03.core20
    (K19RangeInventory03.shallow20 ++ K19RangeInventory03.outer20) trace20=true := by decide +kernel
#print axioms row20
def trace21 : K19RangeTree.Trace := (.ordinary (.split 8545877614591 .low (.clash 1043197951 8545877614591 133529337727)))
theorem row21 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory03.core21
    (K19RangeInventory03.shallow21 ++ K19RangeInventory03.outer21) trace21=true := by decide +kernel
#print axioms row21
def trace22 : K19RangeTree.Trace := (.ordinary (.split 2224893721597 (.split 8545877614591 .low (.clash 1043197951 8545877614591 133529337727)) (.clash 16842751 2224893721597 551903264767)))
theorem row22 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory03.core22
    (K19RangeInventory03.shallow22 ++ K19RangeInventory03.outer22) trace22=true := by decide +kernel
#print axioms row22
def trace23 : K19RangeTree.Trace := (.ordinary .low)
theorem row23 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory03.core23
    (K19RangeInventory03.shallow23 ++ K19RangeInventory03.outer23) trace23=true := by decide +kernel
#print axioms row23
def trace24 : K19RangeTree.Trace := (.ordinary (.split 2282199418117 (.split 3858916811527 (.split 7657878071617 .low (.split 8864946716671 .low (.split 17729893433341 .low (.split 35737357524991 .low (.split 61983880611823 .low (.clash 228223 61983880611823 7657878071617)))))) (.clash 2113567 3858916811527 139055800063)) .high))
theorem row24 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory04.core24
    (K19RangeInventory04.shallow24 ++ K19RangeInventory04.outer24) trace24=true := by decide +kernel
#print axioms row24
def trace25 : K19RangeTree.Trace := (.ordinary (.split 964729202881 (.split 3858916811527 (.split 7657878071617 .low (.split 8864946716671 .low (.split 17729893433341 .low (.split 35737357524991 .low (.split 61983880611823 .low (.clash 228223 61983880611823 7657878071617)))))) (.clash 2113567 3858916811527 139055800063)) (.clash 2113567 964729202881 139055800063)))
theorem row25 : K19RangeTree.check 4538298659766271 w1 K19RangeInventory04.core25
    (K19RangeInventory04.shallow25 ++ K19RangeInventory04.outer25) trace25=true := by decide +kernel
#print axioms row25
def trace75 : K19RangeTree.Trace := (.split 35737357524991 (.split 70910916558847 (.ordinary .low) (.split 567354433470463 (.ordinary (.split 1125762467889151 .low (.clash 8191 1125762467889151 70910916558847))) (.split 1125762467889151 (.split 1139136962034943 (.ordinary (.split 2187477610643713 .low (.clash 8191 2187477610643713 70910916558847))) (.split 2187477610643713 (.split 2269426359468031 (.ordinary (.split 4538298659766271 .low (.clash 8191 4538298659766271 70910916558847))) (.split 4538298659766271 (.split 9076597319532541 (.ordinary (.split 9147646733958913 .low (.clash 8191 9147646733958913 70910916558847))) (.missing 4538298659766271 9076597319532541)) (.ordinary (.clash 8191 4538298659766271 70910916558847)))) (.ordinary (.clash 8191 2187477610643713 70910916558847)))) (.ordinary (.clash 8191 1125762467889151 70910916558847))))) (.ordinary .high))
theorem row75 : K19RangeTree.check 4538298659766271 w0 K19RangeInventory12.core75
    (K19RangeInventory12.shallow75 ++ K19RangeInventory12.outer75) trace75=true := by decide +kernel
#print axioms row75
end K19RangeTree237183
