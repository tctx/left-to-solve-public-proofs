import JointCasePools
import JointListArithmetic
import JointListEulerLink
import JointListReplay
import JointListedMaskSound
import JointOuterBalanceCases
import Mathlib.Data.List.Chain
/-! The two remaining ordinary-support branches for the valuation-ten decomposition. -/


/- Arithmetic certification of ancestry and competing suppliers for the two 3967 cutoffs. -/
namespace JointListed3967
open JointListKernel JointListKernel.Case3967 JointListedMask
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
private abbrev nd := MaskMap.node
private abbrev emptyMap := MaskMap.nil
private def ixBranch1 : MaskMap := (nd (nd (nd (nd (nd emptyMap 3 0 emptyMap) 5 1 (nd emptyMap 7 2 emptyMap)) 19 3 (nd (nd emptyMap 31 4 emptyMap) 223 5 emptyMap)) 607 6 (nd (nd (nd emptyMap 3967 7 emptyMap) 7933 8 emptyMap) 8191 9 (nd (nd emptyMap 16381 10 emptyMap) 16447 11 emptyMap))) 19423 12 (nd (nd (nd (nd emptyMap 63463 13 emptyMap) 126943 14 (nd emptyMap 131071 15 emptyMap)) 155383 16 (nd (nd emptyMap 262111 17 emptyMap) 263167 18 emptyMap)) 524221 19 (nd (nd (nd emptyMap 524287 20 emptyMap) 528391 21 emptyMap) 1015423 22 (nd (nd emptyMap 1048447 23 emptyMap) 1048573 24 emptyMap))))
private def ixBranch2 : MaskMap := (nd (nd (nd (nd (nd emptyMap 2031103 26 emptyMap) 2096893 27 (nd emptyMap 2113567 28 emptyMap)) 4194271 29 (nd (nd emptyMap 7077127 30 emptyMap) 8123383 31 emptyMap)) 8662657 32 (nd (nd (nd emptyMap 9630661 33 emptyMap) 9943873 34 emptyMap) 14154247 35 (nd (nd emptyMap 16248703 36 emptyMap) 16248823 37 emptyMap))) 16777183 38 (nd (nd (nd (nd emptyMap 16842751 39 emptyMap) 17325313 40 (nd emptyMap 17326207 41 emptyMap)) 19886533 42 (nd (nd emptyMap 19966657 43 emptyMap) 28308493 44 emptyMap)) 33548287 45 (nd (nd (nd emptyMap 33554167 46 emptyMap) 56616991 47 emptyMap) 67108351 48 (nd (nd emptyMap 69304831 49 emptyMap) 77044081 50 emptyMap))))
private def ixBranch3 : MaskMap := (nd ixBranch1 1769281 25 ixBranch2)
private def ixBranch4 : MaskMap := (nd (nd (nd (nd (nd emptyMap 94318087 52 emptyMap) 116916223 53 (nd emptyMap 130490497 54 emptyMap)) 134725567 55 (nd (nd emptyMap 134742007 56 emptyMap) 139151107 57 emptyMap)) 154090591 58 (nd (nd (nd emptyMap 188634961 59 emptyMap) 233803903 60 emptyMap) 259979263 61 (nd (nd emptyMap 260948101 62 emptyMap) 268353541 63 emptyMap))) 269484013 64 (nd (nd (nd (nd emptyMap 277205023 65 emptyMap) 318184543 66 (nd emptyMap 377272351 67 emptyMap)) 452936191 68 (nd (nd emptyMap 467579263 69 emptyMap) 519962623 70 emptyMap)) 521961991 71 (nd (nd (nd emptyMap 536866807 72 emptyMap) 554410111 73 emptyMap) 616408327 74 (nd (nd emptyMap 636452863 75 emptyMap) 636484417 76 emptyMap))))
private def ixBranch5 : MaskMap := (nd (nd (nd (nd (nd emptyMap 641466673 78 emptyMap) 754539847 79 (nd emptyMap 942650881 80 emptyMap)) 1039603783 81 (nd (nd emptyMap 1039917313 82 emptyMap) 1043854843 83 emptyMap)) 1073733343 84 (nd (nd (nd emptyMap 1082142703 85 emptyMap) 1108813087 86 emptyMap) 1232705311 87 (nd (nd emptyMap 1272750343 88 emptyMap) 1272815743 89 emptyMap))) 1272971263 90 (nd (nd (nd (nd emptyMap 1277938951 91 emptyMap) 1877959711 92 emptyMap) 2079833983 93 (nd (nd emptyMap 2147205121 94 emptyMap) 2147477503 95 emptyMap)) 2147483647 96 (nd (nd (nd emptyMap 2147907133 97 emptyMap) 2155606003 98 emptyMap) 2164293631 99 (nd (nd emptyMap 2226417727 100 emptyMap) 2465740831 101 emptyMap))))
private def ixBranch6 : MaskMap := (nd ixBranch4 638971903 77 ixBranch5)
private def ixBranch7 : MaskMap := (nd ixBranch3 77055007 51 ixBranch6)
private def ixBranch8 : MaskMap := (nd (nd (nd (nd (nd emptyMap 2545476223 103 emptyMap) 2545476343 104 (nd emptyMap 2545923103 105 emptyMap)) 2545937671 106 (nd (nd emptyMap 2555600647 107 emptyMap) 3018178783 108 emptyMap)) 3156397303 109 (nd (nd (nd emptyMap 3637643791 110 emptyMap) 4159668223 111 emptyMap) 4159700983 112 (nd (nd emptyMap 4192254193 113 emptyMap) 4293656671 114 emptyMap))) 4294148101 115 (nd (nd (nd (nd emptyMap 4310955007 116 emptyMap) 4311201793 117 (nd emptyMap 4311744511 118 emptyMap)) 4328587261 119 (nd (nd emptyMap 4434967357 120 emptyMap) 4930645087 121 emptyMap)) 4930898431 122 (nd (nd (nd emptyMap 5090952703 123 emptyMap) 5091258631 124 emptyMap) 5091590143 125 (nd (nd emptyMap 5091844993 126 emptyMap) 5111168401 127 emptyMap))))
private def ixBranch9 : MaskMap := (nd (nd (nd (nd (nd emptyMap 5111775223 129 emptyMap) 5131743103 130 (nd emptyMap 7246974463 131 emptyMap)) 7482616927 132 (nd (nd emptyMap 7541210623 133 emptyMap) 8350207687 134 emptyMap)) 8587313311 135 (nd (nd (nd emptyMap 8588877823 136 emptyMap) 8621910013 137 emptyMap) 8871018367 138 (nd (nd emptyMap 9901568527 139 emptyMap) 12071861821 140 emptyMap))) 12072715231 141 (nd (nd (nd (nd emptyMap 15454180087 142 emptyMap) 16110701317 143 emptyMap) 16112367217 144 (nd (nd emptyMap 16112748031 145 emptyMap) 16636749061 146 emptyMap)) 16636772863 147 (nd (nd (nd emptyMap 16701630487 148 emptyMap) 17314216957 149 emptyMap) 17314316287 150 (nd (nd emptyMap 17739869431 151 emptyMap) 19723284991 152 emptyMap))))
private def ixBranch10 : MaskMap := (nd ixBranch8 5111755807 128 ixBranch9)
private def ixBranch11 : MaskMap := (nd (nd (nd (nd (nd emptyMap 20367540223 154 emptyMap) 20447023231 155 (nd emptyMap 21034015297 156 emptyMap)) 24145430263 157 (nd (nd emptyMap 25251176647 158 emptyMap) 25251178423 159 emptyMap)) 28983805951 160 (nd (nd (nd emptyMap 30047240323 161 emptyMap) 30047467783 162 emptyMap) 30164828191 163 (nd (nd emptyMap 32225480197 164 emptyMap) 33273350167 165 emptyMap))) 33277345663 166 (nd (nd (nd (nd emptyMap 34366510501 167 emptyMap) 35477574871 168 (nd emptyMap 35622683647 169 emptyMap)) 39444906847 170 (nd (nd emptyMap 39449568337 171 emptyMap) 40730069047 172 emptyMap)) 40730107903 173 (nd (nd (nd emptyMap 40734759943 174 emptyMap) 40735002751 175 emptyMap) 40894046461 176 (nd (nd emptyMap 41051831263 177 emptyMap) 42068030593 178 emptyMap))))
private def ixBranch12 : MaskMap := (nd (nd (nd (nd (nd emptyMap 57975824383 180 emptyMap) 58202300671 181 (nd emptyMap 59860992511 182 emptyMap)) 60083935423 183 (nd (nd emptyMap 61816720351 184 emptyMap) 62061393721 185 emptyMap)) 64450960393 186 (nd (nd (nd emptyMap 66537655423 187 emptyMap) 66810608671 188 emptyMap) 68718952447 189 (nd (nd emptyMap 68733021001 190 emptyMap) 68975297023 191 emptyMap))) 68979490303 192 (nd (nd (nd (nd emptyMap 68987123713 193 emptyMap) 70955831677 194 emptyMap) 78894305407 195 (nd (nd emptyMap 78894688381 196 emptyMap) 78903706591 197 emptyMap)) 81455243263 198 (nd (nd (nd emptyMap 81779220703 199 emptyMap) 81783355921 200 emptyMap) 82102893583 201 (nd (nd emptyMap 82103623681 202 emptyMap) 96958086391 203 emptyMap))))
private def ixBranch13 : MaskMap := (nd ixBranch11 57975799807 179 ixBranch12)
private def ixBranch14 : MaskMap := (nd ixBranch10 20362631383 153 ixBranch13)
private def ixBranch15 : MaskMap := (nd ixBranch7 2465759041 102 ixBranch14)
private def indexMap := ixBranch15
abbrev children := JointSearch.Arm3967.arcs.get
private theorem consRow {f : ℕ→ℕ→Bool} {l r : MaskMap} {v m : ℕ} (hl : Rows f l=true) (hm : f v m=true) (hr : Rows f r=true) : Rows f (.node l v m r)=true := by simp only [Rows,hl,hm,hr,Bool.and_self]
theorem projected100000000 : (pool100000000.map Label.value) = JointSearch.Arm3967.cutPool 100000000 := by decide +kernel
theorem nodup100000000 : (pool100000000.map Label.value).Nodup := by
  have ord : (pool100000000.map Label.value).IsChain (·<·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp ord).imp (fun h => Nat.ne_of_lt h)
private theorem index100000000 : indexed pool100000000 indexMap = true := by decide +kernel
private theorem above100000000row19423 : aboveRow pool100000000 children indexMap 19423 4504703434035200=true := by decide +kernel
private theorem above100000000row607 : aboveRow pool100000000 children indexMap 607 8460772040577088=true := by decide +kernel
private theorem above100000000row19 : aboveRow pool100000000 children indexMap 19 8460772040577096=true := by decide +kernel
private theorem above100000000row5 : aboveRow pool100000000 children indexMap 5 8460772040577098=true := by decide +kernel
private theorem above100000000row3 : aboveRow pool100000000 children indexMap 3 8460772040577099=true := by decide +kernel
private theorem above100000000row7 : aboveRow pool100000000 children indexMap 7 724617924706340=true := by decide +kernel
private theorem above100000000row223 : aboveRow pool100000000 children indexMap 223 724617924706336=true := by decide +kernel
private theorem above100000000row31 : aboveRow pool100000000 children indexMap 31 3536281829138832=true := by decide +kernel
private theorem above100000000row8191 : aboveRow pool100000000 children indexMap 8191 39599741732352=true := by decide +kernel
private theorem above100000000row7933 : aboveRow pool100000000 children indexMap 7933 1125910648463616=true := by decide +kernel
private theorem above100000000row3967 : aboveRow pool100000000 children indexMap 3967 3536281829138816=true := by decide +kernel
private theorem above100000000row16447 : aboveRow pool100000000 children indexMap 16447 8796093024256=true := by decide +kernel
private theorem above100000000row16381 : aboveRow pool100000000 children indexMap 16381 39582418600960=true := by decide +kernel
private theorem above100000000row524221 : aboveRow pool100000000 children indexMap 524221 524288=true := by decide +kernel
private theorem above100000000row131071 : aboveRow pool100000000 children indexMap 131071 351844257792000=true := by decide +kernel
private theorem above100000000row126943 : aboveRow pool100000000 children indexMap 126943 68719493120=true := by decide +kernel
private theorem above100000000row63463 : aboveRow pool100000000 children indexMap 63463 1125899906850816=true := by decide +kernel
private theorem above100000000row263167 : aboveRow pool100000000 children indexMap 263167 262144=true := by decide +kernel
private theorem above100000000row262111 : aboveRow pool100000000 children indexMap 262111 655360=true := by decide +kernel
private theorem above100000000row1015423 : aboveRow pool100000000 children indexMap 1015423 2151677952=true := by decide +kernel
private theorem above100000000row528391 : aboveRow pool100000000 children indexMap 528391 2097152=true := by decide +kernel
private theorem above100000000row524287 : aboveRow pool100000000 children indexMap 524287 274895732736=true := by decide +kernel
private theorem above100000000row2113567 : aboveRow pool100000000 children indexMap 2113567 268435456=true := by decide +kernel
private theorem above100000000row1048573 : aboveRow pool100000000 children indexMap 1048573 16777216=true := by decide +kernel
private theorem aboveOK100000000 : Rows (aboveRow pool100000000 children indexMap) above100000000=true := (consRow (consRow (consRow (consRow (consRow rfl above100000000row3 rfl) above100000000row5 (consRow rfl above100000000row7 rfl)) above100000000row19 (consRow (consRow rfl above100000000row31 rfl) above100000000row223 rfl)) above100000000row607 (consRow (consRow (consRow rfl above100000000row3967 rfl) above100000000row7933 rfl) above100000000row8191 (consRow (consRow rfl above100000000row16381 rfl) above100000000row16447 rfl))) above100000000row19423 (consRow (consRow (consRow (consRow rfl above100000000row63463 rfl) above100000000row126943 rfl) above100000000row131071 (consRow (consRow rfl above100000000row262111 rfl) above100000000row263167 rfl)) above100000000row524221 (consRow (consRow (consRow rfl above100000000row524287 rfl) above100000000row528391 rfl) above100000000row1015423 (consRow (consRow rfl above100000000row1048573 rfl) above100000000row2113567 rfl))))
theorem above100000000_sound {X : Finset ℕ} (listed : ∀p∈X,p∈pool100000000.map Label.value)
    (closed : ∀p∈X,∀c∈children p,c∈X) {v : ℕ} {p : Label} (pm : p∈pool100000000)
    (hp : p.value∈X) (hit : (above100000000.get v).testBit p.index=true) : v∈X :=
  JointListedMask.above index100000000 aboveOK100000000 listed closed pm hp hit
#print axioms above100000000_sound
private theorem clash100000000row8191 : clashRow pool100000000 children indexMap 8191 0=true := by decide +kernel
private theorem clash100000000row31 : clashRow pool100000000 children indexMap 31 0=true := by decide +kernel
private theorem clash100000000row7 : clashRow pool100000000 children indexMap 7 0=true := by decide +kernel
private theorem clash100000000row5 : clashRow pool100000000 children indexMap 5 0=true := by decide +kernel
private theorem clash100000000row3 : clashRow pool100000000 children indexMap 3 0=true := by decide +kernel
private theorem clash100000000row19 : clashRow pool100000000 children indexMap 19 0=true := by decide +kernel
private theorem clash100000000row3967 : clashRow pool100000000 children indexMap 3967 0=true := by decide +kernel
private theorem clash100000000row607 : clashRow pool100000000 children indexMap 607 0=true := by decide +kernel
private theorem clash100000000row223 : clashRow pool100000000 children indexMap 223 0=true := by decide +kernel
private theorem clash100000000row7933 : clashRow pool100000000 children indexMap 7933 2410371180675072=true := by decide +kernel
private theorem clash100000000row524287 : clashRow pool100000000 children indexMap 524287 0=true := by decide +kernel
private theorem clash100000000row263167 : clashRow pool100000000 children indexMap 263167 0=true := by decide +kernel
private theorem clash100000000row262111 : clashRow pool100000000 children indexMap 262111 39599741076480=true := by decide +kernel
private theorem clash100000000row16447 : clashRow pool100000000 children indexMap 16447 0=true := by decide +kernel
private theorem clash100000000row524221 : clashRow pool100000000 children indexMap 524221 0=true := by decide +kernel
private theorem clash100000000row1015423 : clashRow pool100000000 children indexMap 1015423 1125908496785408=true := by decide +kernel
private theorem clash100000000row528391 : clashRow pool100000000 children indexMap 528391 0=true := by decide +kernel
private theorem clash100000000row1048573 : clashRow pool100000000 children indexMap 1048573 274877906944=true := by decide +kernel
private theorem clashOK100000000 : Rows (clashRow pool100000000 children indexMap) clash100000000=true := (consRow (consRow (consRow (consRow (consRow rfl clash100000000row3 rfl) clash100000000row5 rfl) clash100000000row7 (consRow rfl clash100000000row19 rfl)) clash100000000row31 (consRow (consRow (consRow rfl clash100000000row223 rfl) clash100000000row607 rfl) clash100000000row3967 (consRow rfl clash100000000row7933 rfl))) clash100000000row8191 (consRow (consRow (consRow (consRow rfl clash100000000row16447 rfl) clash100000000row262111 rfl) clash100000000row263167 (consRow rfl clash100000000row524221 rfl)) clash100000000row524287 (consRow (consRow rfl clash100000000row528391 rfl) clash100000000row1015423 (consRow rfl clash100000000row1048573 rfl))))
theorem clash100000000_sound {X Y : Finset ℕ} (listed : ∀p∈Y,p∈pool100000000.map Label.value)
    (closed : ∀p∈Y,∀c∈children p,c∈Y) (unique : ∀a∈X,∀b∈Y,∀c∈children a,c∈children b → a=b)
    {v : ℕ} {p : Label} (pm : p∈pool100000000) (hv : v∈X) (hp : p.value∈Y)
    (hit : (clash100000000.get v).testBit p.index=true) : False :=
  JointListedMask.clash index100000000 clashOK100000000 listed closed unique pm hv hp hit
#print axioms clash100000000_sound
#print axioms projected100000000
#print axioms nodup100000000
theorem projected100000000000 : (pool100000000000.map Label.value) = JointSearch.Arm3967.cutPool 100000000000 := by decide +kernel
theorem nodup100000000000 : (pool100000000000.map Label.value).Nodup := by
  have ord : (pool100000000000.map Label.value).IsChain (·<·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp ord).imp (fun h => Nat.ne_of_lt h)
private theorem index100000000000 : indexed pool100000000000 indexMap = true := by decide +kernel
private theorem above100000000000row263167 : aboveRow pool100000000000 children indexMap 263167 1619492343510780969926117534310859139875055854594161673240576=true := by decide +kernel
private theorem above100000000000row7933 : aboveRow pool100000000000 children indexMap 7933 50511054595137097504638191285018447275690841760708228555008=true := by decide +kernel
private theorem above100000000000row31 : aboveRow pool100000000000 children indexMap 31 353778899195259204676242684858092420431708437819534444880272=true := by decide +kernel
private theorem above100000000000row7 : aboveRow pool100000000000 children indexMap 7 26775380298741915787884365779780477648713375289319930986532=true := by decide +kernel
private theorem above100000000000row5 : aboveRow pool100000000000 children indexMap 5 25687543902483166673556875773125681922942321950428342192771146=true := by decide +kernel
private theorem above100000000000row3 : aboveRow pool100000000000 children indexMap 3 25687543902483166673556875773125681922942321950428342192771147=true := by decide +kernel
private theorem above100000000000row19 : aboveRow pool100000000000 children indexMap 19 25687543902483166673556875773125681922942321950428342192771144=true := by decide +kernel
private theorem above100000000000row607 : aboveRow pool100000000000 children indexMap 607 25687543902483166673556875773125681922942321950428342192771136=true := by decide +kernel
private theorem above100000000000row223 : aboveRow pool100000000000 children indexMap 223 26775380298741915787884365779780477648713375289319930986528=true := by decide +kernel
private theorem above100000000000row3967 : aboveRow pool100000000000 children indexMap 3967 353778899195259204676242684858092420431708437819534444880256=true := by decide +kernel
private theorem above100000000000row19423 : aboveRow pool100000000000 children indexMap 19423 8863292366346516844923712254051660563730346532289788139081728=true := by decide +kernel
private theorem above100000000000row16381 : aboveRow pool100000000000 children indexMap 16381 401746771403230333352401678668802188309862776481848630445056=true := by decide +kernel
private theorem above100000000000row8191 : aboveRow pool100000000000 children indexMap 8191 536900636102210046656135496731050953072456579107435041129984=true := by decide +kernel
private theorem above100000000000row16447 : aboveRow pool100000000000 children indexMap 16447 16876380334445552901142207813961421446567155848178410702505984=true := by decide +kernel
private theorem above100000000000row131071 : aboveRow pool100000000000 children indexMap 131071 13338865135863239551257735360526242491873328104583775420416=true := by decide +kernel
private theorem above100000000000row126943 : aboveRow pool100000000000 children indexMap 126943 201259577477526932334097162757094946686976643553337840517120=true := by decide +kernel
private theorem above100000000000row262111 : aboveRow pool100000000000 children indexMap 262111 655360=true := by decide +kernel
private theorem above100000000000row4194271 : aboveRow pool100000000000 children indexMap 4194271 23945242826029598482440902553182259951599092802519040=true := by decide +kernel
private theorem above100000000000row1048573 : aboveRow pool100000000000 children indexMap 1048573 5444517870774629496671125887705080135680=true := by decide +kernel
private theorem above100000000000row528391 : aboveRow pool100000000000 children indexMap 528391 1427247692716344474775657856161459786336960512=true := by decide +kernel
private theorem above100000000000row524287 : aboveRow pool100000000000 children indexMap 524287 6177919417168014493668420875382317653190980759431675904=true := by decide +kernel
private theorem above100000000000row524221 : aboveRow pool100000000000 children indexMap 524221 524288=true := by decide +kernel
private theorem above100000000000row1048447 : aboveRow pool100000000000 children indexMap 1048447 5986310795797492700664795358899415756870017186004992=true := by decide +kernel
private theorem above100000000000row2031103 : aboveRow pool100000000000 children indexMap 2031103 98079737999443084229380906067179512125045224438990110720=true := by decide +kernel
private theorem above100000000000row1769281 : aboveRow pool100000000000 children indexMap 1769281 1570041869785438944464136832602985320427816270695757774848=true := by decide +kernel
private theorem above100000000000row2113567 : aboveRow pool100000000000 children indexMap 2113567 6427752177047653115266495592710279889959468058903048244690944=true := by decide +kernel
private theorem above100000000000row16777183 : aboveRow pool100000000000 children indexMap 16777183 274877906944=true := by decide +kernel
private theorem above100000000000row9943873 : aboveRow pool100000000000 children indexMap 9943873 100433627766189748110555946827245129461451524639434821599232=true := by decide +kernel
private theorem above100000000000row7077127 : aboveRow pool100000000000 children indexMap 7077127 1532495540865888858358347027150309183618739123257344000=true := by decide +kernel
private theorem above100000000000row14154247 : aboveRow pool100000000000 children indexMap 14154247 1569275621284255181369505550792004107595883009070048739328=true := by decide +kernel
private theorem above100000000000row56616991 : aboveRow pool100000000000 children indexMap 56616991 140737488355328=true := by decide +kernel
private theorem above100000000000row16842751 : aboveRow pool100000000000 children indexMap 16842751 5846006549323611672814739330883650880841233465344=true := by decide +kernel
private theorem above100000000000row67108351 : aboveRow pool100000000000 children indexMap 67108351 4722366764344621924352=true := by decide +kernel
private theorem aboveOK100000000000 : Rows (aboveRow pool100000000000 children indexMap) above100000000000=true := (consRow (consRow (consRow (consRow (consRow (consRow rfl above100000000000row3 rfl) above100000000000row5 rfl) above100000000000row7 (consRow rfl above100000000000row19 rfl)) above100000000000row31 (consRow (consRow rfl above100000000000row223 rfl) above100000000000row607 (consRow rfl above100000000000row3967 rfl))) above100000000000row7933 (consRow (consRow (consRow rfl above100000000000row8191 rfl) above100000000000row16381 (consRow rfl above100000000000row16447 rfl)) above100000000000row19423 (consRow (consRow rfl above100000000000row126943 rfl) above100000000000row131071 (consRow rfl above100000000000row262111 rfl)))) above100000000000row263167 (consRow (consRow (consRow (consRow (consRow rfl above100000000000row524221 rfl) above100000000000row524287 rfl) above100000000000row528391 (consRow rfl above100000000000row1048447 rfl)) above100000000000row1048573 (consRow (consRow rfl above100000000000row1769281 rfl) above100000000000row2031103 (consRow rfl above100000000000row2113567 rfl))) above100000000000row4194271 (consRow (consRow (consRow rfl above100000000000row7077127 rfl) above100000000000row9943873 (consRow rfl above100000000000row14154247 rfl)) above100000000000row16777183 (consRow (consRow rfl above100000000000row16842751 rfl) above100000000000row56616991 (consRow rfl above100000000000row67108351 rfl)))))
theorem above100000000000_sound {X : Finset ℕ} (listed : ∀p∈X,p∈pool100000000000.map Label.value)
    (closed : ∀p∈X,∀c∈children p,c∈X) {v : ℕ} {p : Label} (pm : p∈pool100000000000)
    (hp : p.value∈X) (hit : (above100000000000.get v).testBit p.index=true) : v∈X :=
  JointListedMask.above index100000000000 aboveOK100000000000 listed closed pm hp hit
#print axioms above100000000000_sound
private theorem clash100000000000row131071 : clashRow pool100000000000 children indexMap 131071 0=true := by decide +kernel
private theorem clash100000000000row223 : clashRow pool100000000000 children indexMap 223 0=true := by decide +kernel
private theorem clash100000000000row7 : clashRow pool100000000000 children indexMap 7 0=true := by decide +kernel
private theorem clash100000000000row5 : clashRow pool100000000000 children indexMap 5 0=true := by decide +kernel
private theorem clash100000000000row3 : clashRow pool100000000000 children indexMap 3 0=true := by decide +kernel
private theorem clash100000000000row31 : clashRow pool100000000000 children indexMap 31 0=true := by decide +kernel
private theorem clash100000000000row19 : clashRow pool100000000000 children indexMap 19 0=true := by decide +kernel
private theorem clash100000000000row8191 : clashRow pool100000000000 children indexMap 8191 0=true := by decide +kernel
private theorem clash100000000000row3967 : clashRow pool100000000000 children indexMap 3967 0=true := by decide +kernel
private theorem clash100000000000row607 : clashRow pool100000000000 children indexMap 607 0=true := by decide +kernel
private theorem clash100000000000row16447 : clashRow pool100000000000 children indexMap 16447 0=true := by decide +kernel
private theorem clash100000000000row528391 : clashRow pool100000000000 children indexMap 528391 0=true := by decide +kernel
private theorem clash100000000000row524221 : clashRow pool100000000000 children indexMap 524221 0=true := by decide +kernel
private theorem clash100000000000row263167 : clashRow pool100000000000 children indexMap 263167 0=true := by decide +kernel
private theorem clash100000000000row262111 : clashRow pool100000000000 children indexMap 262111 536900636102210046656135496731050953072456579107435040474112=true := by decide +kernel
private theorem clash100000000000row524287 : clashRow pool100000000000 children indexMap 524287 0=true := by decide +kernel
private theorem clash100000000000row2031103 : clashRow pool100000000000 children indexMap 2031103 353778899195259204676242684853021818030795520213410125996288=true := by decide +kernel
private theorem clash100000000000row1769281 : clashRow pool100000000000 children indexMap 1769281 377409598267442269499290975552997447986687652123689858654464=true := by decide +kernel
private theorem clash100000000000row1048573 : clashRow pool100000000000 children indexMap 1048573 6177919417168009049150550100752820982065093054350491648=true := by decide +kernel
private theorem clash100000000000row2113567 : clashRow pool100000000000 children indexMap 2113567 0=true := by decide +kernel
private theorem clashOK100000000000 : Rows (clashRow pool100000000000 children indexMap) clash100000000000=true := (consRow (consRow (consRow (consRow (consRow rfl clash100000000000row3 rfl) clash100000000000row5 rfl) clash100000000000row7 (consRow (consRow rfl clash100000000000row19 rfl) clash100000000000row31 rfl)) clash100000000000row223 (consRow (consRow (consRow rfl clash100000000000row607 rfl) clash100000000000row3967 rfl) clash100000000000row8191 (consRow rfl clash100000000000row16447 rfl))) clash100000000000row131071 (consRow (consRow (consRow (consRow rfl clash100000000000row262111 rfl) clash100000000000row263167 rfl) clash100000000000row524221 (consRow rfl clash100000000000row524287 rfl)) clash100000000000row528391 (consRow (consRow (consRow rfl clash100000000000row1048573 rfl) clash100000000000row1769281 rfl) clash100000000000row2031103 (consRow rfl clash100000000000row2113567 rfl))))
theorem clash100000000000_sound {X Y : Finset ℕ} (listed : ∀p∈Y,p∈pool100000000000.map Label.value)
    (closed : ∀p∈Y,∀c∈children p,c∈Y) (unique : ∀a∈X,∀b∈Y,∀c∈children a,c∈children b → a=b)
    {v : ℕ} {p : Label} (pm : p∈pool100000000000) (hv : v∈X) (hp : p.value∈Y)
    (hit : (clash100000000000.get v).testBit p.index=true) : False :=
  JointListedMask.clash index100000000000 clashOK100000000000 listed closed unique pm hv hp hit
#print axioms clash100000000000_sound
#print axioms projected100000000000
#print axioms nodup100000000000
end JointListed3967


/- Arithmetic certification of ancestry and competing suppliers for the two 4111 cutoffs. -/
namespace JointListed4111
open JointListKernel JointListKernel.Case4111 JointListedMask
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
private abbrev nd := MaskMap.node
private abbrev emptyMap := MaskMap.nil
private def ixBranch1 : MaskMap := (nd (nd (nd (nd (nd emptyMap 3 0 emptyMap) 5 1 (nd emptyMap 7 2 emptyMap)) 19 3 (nd (nd emptyMap 31 4 emptyMap) 223 5 emptyMap)) 607 6 (nd (nd (nd emptyMap 4111 7 emptyMap) 8191 8 (nd emptyMap 8221 9 emptyMap)) 16381 10 (nd (nd emptyMap 16447 11 emptyMap) 19423 12 emptyMap))) 32887 13 (nd (nd (nd (nd emptyMap 37633 14 emptyMap) 63487 15 (nd emptyMap 131071 16 emptyMap)) 155383 17 (nd (nd emptyMap 253951 18 emptyMap) 262111 19 emptyMap)) 263071 20 (nd (nd (nd emptyMap 263167 21 emptyMap) 507901 22 emptyMap) 524221 23 (nd (nd emptyMap 524287 24 emptyMap) 528391 25 emptyMap))))
private def ixBranch2 : MaskMap := (nd (nd (nd (nd (nd emptyMap 1019713 27 emptyMap) 1048447 28 (nd emptyMap 1048573 29 emptyMap)) 1052287 30 (nd (nd emptyMap 2096893 31 emptyMap) 2104567 32 emptyMap)) 2113567 33 (nd (nd (nd emptyMap 4095037 34 emptyMap) 4194271 35 (nd emptyMap 4209151 36 emptyMap)) 4226107 37 (nd (nd emptyMap 4990753 38 emptyMap) 7334023 39 emptyMap))) 8126401 40 (nd (nd (nd (nd emptyMap 8126431 41 emptyMap) 8418271 42 (nd emptyMap 8451187 43 emptyMap)) 8662657 44 (nd (nd emptyMap 9943873 45 emptyMap) 9980293 46 emptyMap)) 14157823 47 (nd (nd (nd emptyMap 15744961 48 emptyMap) 16249951 49 emptyMap) 16252801 50 (nd (nd emptyMap 16252861 51 emptyMap) 16310401 52 emptyMap))))
private def ixBranch3 : MaskMap := (nd ixBranch1 602143 26 ixBranch2)
private def ixBranch4 : MaskMap := (nd (nd (nd (nd (nd emptyMap 16316353 54 emptyMap) 16777183 55 (nd emptyMap 16842751 56 emptyMap)) 16904431 57 (nd (nd emptyMap 17325313 58 emptyMap) 17326207 59 emptyMap)) 19886533 60 (nd (nd (nd emptyMap 19966657 61 emptyMap) 32505727 62 (nd emptyMap 32505793 63 emptyMap)) 32620801 64 (nd (nd emptyMap 33548287 65 emptyMap) 33554167 66 emptyMap))) 33673207 67 (nd (nd (nd (nd emptyMap 38686723 68 emptyMap) 45686461 69 (nd emptyMap 65003713 70 emptyMap)) 65011447 71 (nd (nd emptyMap 65241601 72 emptyMap) 65241607 73 emptyMap)) 67108351 74 (nd (nd (nd emptyMap 67346143 75 emptyMap) 67593061 76 emptyMap) 69304831 77 (nd (nd emptyMap 77070463 78 emptyMap) 91372921 79 emptyMap))))
private def ixBranch5 : MaskMap := (nd (nd (nd (nd (nd emptyMap 116916223 81 emptyMap) 130530823 82 (nd emptyMap 131041153 83 emptyMap)) 134725567 84 (nd (nd emptyMap 134742007 85 emptyMap) 139151107 86 emptyMap)) 149331463 87 (nd (nd (nd emptyMap 159684703 88 emptyMap) 182745847 89 (nd emptyMap 188634961 90 emptyMap)) 233803903 91 (nd (nd emptyMap 253892293 92 emptyMap) 260045791 93 emptyMap))) 260046847 94 (nd (nd (nd (nd emptyMap 261030787 95 emptyMap) 261061627 96 (nd emptyMap 261061663 97 emptyMap)) 268353541 98 (nd (nd emptyMap 268542397 99 emptyMap) 268549087 100 emptyMap)) 269484013 101 (nd (nd (nd emptyMap 277205023 102 emptyMap) 309493783 103 emptyMap) 318184543 104 (nd (nd emptyMap 319368193 105 emptyMap) 377272351 106 emptyMap))))
private def ixBranch6 : MaskMap := (nd ixBranch4 94318087 80 ixBranch5)
private def ixBranch7 : MaskMap := (nd ixBranch3 16315423 53 ixBranch6)
private def ixBranch8 : MaskMap := (nd (nd (nd (nd (nd emptyMap 467579263 108 emptyMap) 520029463 109 (nd emptyMap 521990113 110 emptyMap)) 536866807 111 (nd (nd emptyMap 537112447 112 emptyMap) 538754833 113 emptyMap)) 538770943 114 (nd (nd (nd emptyMap 540744487 115 emptyMap) 543054877 116 (nd emptyMap 554410111 117 emptyMap)) 616482553 118 (nd (nd emptyMap 618972163 119 emptyMap) 636452863 120 emptyMap))) 636484417 121 (nd (nd (nd (nd emptyMap 638797087 122 emptyMap) 638816383 123 (nd emptyMap 638971903 124 emptyMap)) 641466673 125 (nd (nd emptyMap 730965181 126 emptyMap) 754539847 127 emptyMap)) 942650881 128 (nd (nd (nd emptyMap 1007496961 129 emptyMap) 1043853253 130 emptyMap) 1043865727 131 (nd (nd emptyMap 1043868703 132 emptyMap) 1043996671 133 emptyMap))))
private def ixBranch9 : MaskMap := (nd (nd (nd (nd (nd emptyMap 1047947311 135 emptyMap) 1048329223 136 (nd emptyMap 1073733343 137 emptyMap)) 1077538303 138 (nd (nd emptyMap 1077542911 139 emptyMap) 1082142703 140 emptyMap)) 1085977657 141 (nd (nd (nd emptyMap 1108813087 142 emptyMap) 1238008063 143 (nd emptyMap 1272750343 144 emptyMap)) 1272815743 145 (nd (nd emptyMap 1272971263 146 emptyMap) 1277594173 147 emptyMap))) 1277938951 148 (nd (nd (nd (nd emptyMap 1461930361 149 emptyMap) 1812172927 150 (nd emptyMap 1818837703 151 emptyMap)) 1877959711 152 (nd (nd emptyMap 1884614923 153 emptyMap) 2015347447 154 emptyMap)) 2015355007 155 (nd (nd (nd emptyMap 2015355073 156 emptyMap) 2080366303 157 emptyMap) 2081255431 158 (nd (nd emptyMap 2087731423 159 emptyMap) 2087739391 160 emptyMap))))
private def ixBranch10 : MaskMap := (nd ixBranch8 1044246583 134 ixBranch9)
private def ixBranch11 : MaskMap := (nd (nd (nd (nd (nd emptyMap 2088374143 162 emptyMap) 2096655487 163 (nd emptyMap 2096658463 164 emptyMap)) 2147205121 165 (nd (nd emptyMap 2147477503 166 emptyMap) 2147483647 167 emptyMap)) 2155606003 168 (nd (nd (nd emptyMap 2163635743 169 emptyMap) 2164293631 170 (nd emptyMap 2226417727 171 emptyMap)) 2466216001 172 (nd (nd emptyMap 2475047143 173 emptyMap) 2475112663 174 emptyMap))) 2475950263 175 (nd (nd (nd (nd emptyMap 2545476223 176 emptyMap) 2545476343 177 (nd emptyMap 2545923103 178 emptyMap)) 2545937671 179 (nd (nd emptyMap 2554945543 180 emptyMap) 2555600647 181 emptyMap)) 2923933471 182 (nd (nd (nd emptyMap 3018178783 183 emptyMap) 3270974257 184 emptyMap) 3637233463 185 (nd (nd emptyMap 4044979261 186 emptyMap) 4044979447 187 emptyMap))))
private def ixBranch12 : MaskMap := (nd (nd (nd (nd (nd emptyMap 4160716831 189 emptyMap) 4160741383 190 (nd emptyMap 4174969081 191 emptyMap)) 4175462911 192 (nd (nd emptyMap 4293656671 193 emptyMap) 4294148101 194 emptyMap)) 4296785407 195 (nd (nd (nd emptyMap 4309629061 196 emptyMap) 4310169727 197 emptyMap) 4310171647 198 (nd (nd emptyMap 4310663047 199 emptyMap) 4310687713 200 emptyMap))) 4310955007 201 (nd (nd (nd (nd emptyMap 4311201793 202 emptyMap) 4311744511 203 (nd emptyMap 4326991807 204 emptyMap)) 4326991813 205 (nd (nd emptyMap 4327139911 206 emptyMap) 4327534591 207 emptyMap)) 4328587261 208 (nd (nd (nd emptyMap 4434967357 209 emptyMap) 4951745443 210 emptyMap) 5090952703 211 (nd (nd emptyMap 5091258631 212 emptyMap) 5091590143 213 emptyMap))))
private def ixBranch13 : MaskMap := (nd ixBranch11 4046221183 188 ixBranch12)
private def ixBranch14 : MaskMap := (nd ixBranch10 2088118831 161 ixBranch13)
private def ixBranch15 : MaskMap := (nd ixBranch7 454654183 107 ixBranch14)
private def ixBranch16 : MaskMap := (nd (nd (nd (nd (nd emptyMap 5111168401 215 emptyMap) 5111755807 216 (nd emptyMap 5111775223 217 emptyMap)) 5130493897 218 (nd (nd emptyMap 5131743103 219 emptyMap) 5847566071 220 emptyMap)) 7248691711 221 (nd (nd (nd emptyMap 7248750583 222 emptyMap) 7482616927 223 (nd emptyMap 7541210623 224 emptyMap)) 8059975687 225 (nd (nd emptyMap 8061419551 226 emptyMap) 8319974911 227 emptyMap))) 8320475263 228 (nd (nd (nd (nd emptyMap 8321465311 229 emptyMap) 8350826023 230 (nd emptyMap 8350924927 231 emptyMap)) 8350949623 232 (nd (nd emptyMap 8352477373 233 emptyMap) 8353940227 234 emptyMap)) 8353955647 235 (nd (nd (nd emptyMap 8353972063 236 emptyMap) 8354004433 237 emptyMap) 8587313311 238 (nd (nd emptyMap 8588877823 239 emptyMap) 8593570813 240 emptyMap))))
private def ixBranch17 : MaskMap := (nd (nd (nd (nd (nd emptyMap 8620331233 242 emptyMap) 8621391871 243 (nd emptyMap 8621910013 244 emptyMap)) 8655068671 245 (nd (nd emptyMap 8688878047 246 emptyMap) 8871018367 247 emptyMap)) 8903234413 248 (nd (nd (nd emptyMap 8903503351 249 emptyMap) 9864285373 250 (nd emptyMap 9864864007 251 emptyMap)) 9865450813 252 (nd (nd emptyMap 9903801343 253 emptyMap) 10220753407 254 emptyMap))) 11695442911 255 (nd (nd (nd (nd emptyMap 11696025631 256 emptyMap) 12071861821 257 (nd emptyMap 12072715231 258 emptyMap)) 14553358207 259 (nd (nd emptyMap 15018195463 260 emptyMap) 15076919383 261 emptyMap)) 15454180087 262 (nd (nd (nd emptyMap 16119951391 263 emptyMap) 16122650623 264 emptyMap) 16122778591 265 (nd (nd emptyMap 16181693533 266 emptyMap) 16640704543 267 emptyMap))))
private def ixBranch18 : MaskMap := (nd ixBranch16 8620310527 241 ixBranch17)
private def ixBranch19 : MaskMap := (nd (nd (nd (nd (nd emptyMap 16642867327 269 emptyMap) 16642930621 270 (nd emptyMap 16650043447 271 emptyMap)) 16701399853 272 (nd (nd emptyMap 16701843463 273 emptyMap) 16706895493 274 emptyMap)) 16707882511 275 (nd (nd (nd emptyMap 16762569673 276 emptyMap) 16763079127 277 (nd emptyMap 16767092227 278 emptyMap)) 16773267703 279 (nd (nd emptyMap 16834701217 280 emptyMap) 17187597121 281 emptyMap))) 17238565633 282 (nd (nd (nd (nd emptyMap 17239102303 283 emptyMap) 17254737391 284 (nd emptyMap 17308028911 285 emptyMap)) 17309085943 286 (nd (nd emptyMap 17314216957 287 emptyMap) 17314316287 288 emptyMap)) 17377755067 289 (nd (nd (nd emptyMap 17377756063 290 emptyMap) 17377756093 291 emptyMap) 17739869431 292 (nd (nd emptyMap 17804842711 293 emptyMap) 19728533113 294 emptyMap))))
private def ixBranch20 : MaskMap := (nd (nd (nd (nd (nd emptyMap 19729728013 296 emptyMap) 19730743807 297 (nd emptyMap 19730973253 298 emptyMap)) 19731016957 299 (nd (nd emptyMap 19806905311 300 emptyMap) 19808052541 301 emptyMap)) 20362631383 302 (nd (nd (nd emptyMap 20367540223 303 emptyMap) 20438589823 304 (nd emptyMap 20439641983 305 emptyMap)) 20447023231 306 (nd (nd emptyMap 20519484463 307 emptyMap) 21034015297 308 emptyMap))) 22660485151 309 (nd (nd (nd (nd emptyMap 22661049661 310 emptyMap) 23390846977 311 (nd emptyMap 23390885761 312 emptyMap)) 24145430263 313 (nd (nd emptyMap 28991518183 314 emptyMap) 28995223303 315 emptyMap)) 29097867703 316 (nd (nd (nd emptyMap 29101403263 317 emptyMap) 30036480127 318 emptyMap) 30040162303 319 (nd (nd emptyMap 30047240323 320 emptyMap) 30047467783 321 emptyMap))))
private def ixBranch21 : MaskMap := (nd ixBranch19 19729601041 295 ixBranch20)
private def ixBranch22 : MaskMap := (nd ixBranch18 16640901127 268 ixBranch21)
private def ixBranch23 : MaskMap := (nd (nd (nd (nd (nd emptyMap 30157504903 323 emptyMap) 30164828191 324 (nd emptyMap 32245681183 325 emptyMap)) 32371641871 326 (nd (nd emptyMap 33279377503 327 emptyMap) 33279899647 328 emptyMap)) 33285860863 329 (nd (nd (nd emptyMap 33285865471 330 emptyMap) 33300086893 331 (nd emptyMap 33403821343 332 emptyMap)) 33409901311 333 (nd (nd emptyMap 33415765021 334 emptyMap) 33415924363 335 emptyMap))) 33526158751 336 (nd (nd (nd (nd emptyMap 33534183427 337 emptyMap) 33538393087 338 (nd emptyMap 34373426497 339 emptyMap)) 34373426881 340 (nd (nd emptyMap 34474928407 341 emptyMap) 34475026693 342 emptyMap)) 34477164031 343 (nd (nd (nd emptyMap 34508557807 344 emptyMap) 34616057821 345 emptyMap) 34617119287 346 (nd (nd emptyMap 34620274687 347 emptyMap) 34755512191 348 emptyMap))))
private def ixBranch24 : MaskMap := (nd (nd (nd (nd (nd emptyMap 35614015687 350 emptyMap) 35622683647 351 (nd emptyMap 39456243583 352 emptyMap)) 39457226503 353 (nd (nd emptyMap 39457288063 354 emptyMap) 39459456031 355 emptyMap)) 39460759543 356 (nd (nd (nd emptyMap 39461996281 357 emptyMap) 39601740823 358 (nd emptyMap 40730069047 359 emptyMap)) 40730107903 360 (nd (nd emptyMap 40734759943 361 emptyMap) 40735002751 362 emptyMap))) 40879109407 363 (nd (nd (nd (nd emptyMap 40879266013 364 emptyMap) 40879273297 365 (nd emptyMap 40894046461 366 emptyMap)) 41051831263 367 (nd (nd emptyMap 42068030593 368 emptyMap) 45322099321 369 emptyMap)) 46781470327 370 (nd (nd (nd emptyMap 46781771551 371 emptyMap) 57990004663 372 emptyMap) 57990216967 373 (nd (nd emptyMap 58195680247 374 emptyMap) 58202814463 375 emptyMap))))
private def ixBranch25 : MaskMap := (nd ixBranch23 35477574871 349 ixBranch24)
private def ixBranch26 : MaskMap := (nd (nd (nd (nd (nd emptyMap 58216751071 377 emptyMap) 59860992511 378 (nd emptyMap 60072990583 379 emptyMap)) 60083935423 380 (nd (nd emptyMap 61816720351 381 emptyMap) 62061393721 382 emptyMap)) 64478793913 383 (nd (nd (nd emptyMap 64479805567 384 emptyMap) 64491356407 385 (nd emptyMap 64739538943 386 emptyMap)) 64743283741 387 (nd (nd emptyMap 66571722487 388 emptyMap) 66807400447 389 emptyMap))) 66807660481 390 (nd (nd (nd (nd emptyMap 66819753463 391 emptyMap) 66823499311 392 (nd emptyMap 66823881727 393 emptyMap)) 66831776503 394 (nd (nd emptyMap 68718952447 395 emptyMap) 68746853887 396 emptyMap)) 68748566527 397 (nd (nd (nd emptyMap 68962203781 398 emptyMap) 68975297023 399 emptyMap) 68979490303 400 (nd (nd emptyMap 68987123713 401 emptyMap) 69227922943 402 emptyMap))))
private def ixBranch27 : MaskMap := (nd (nd (nd (nd (nd emptyMap 69511024381 404 emptyMap) 70955831677 405 (nd emptyMap 71219107261 406 emptyMap)) 76446471943 407 (nd (nd emptyMap 78909766783 408 emptyMap) 78912186103 409 emptyMap)) 78918404167 410 (nd (nd (nd emptyMap 78921895417 411 emptyMap) 79201433341 412 emptyMap) 79223620087 413 (nd (nd emptyMap 79227621247 414 emptyMap) 79228435963 415 emptyMap))) 79228436863 416 (nd (nd (nd (nd emptyMap 79232214961 417 emptyMap) 81455243263 418 (nd emptyMap 81504646423 419 emptyMap)) 81761817727 420 (nd (nd emptyMap 81779220703 421 emptyMap) 81783355921 422 emptyMap)) 82082931037 423 (nd (nd (nd emptyMap 82102893583 424 emptyMap) 82103623681 425 emptyMap) 93565871071 426 (nd (nd emptyMap 93568205047 427 emptyMap) 96958086391 428 emptyMap))))
private def ixBranch28 : MaskMap := (nd ixBranch26 69485651293 403 ixBranch27)
private def ixBranch29 : MaskMap := (nd ixBranch25 58209865723 376 ixBranch28)
private def ixBranch30 : MaskMap := (nd ixBranch22 30156589711 322 ixBranch29)
private def ixBranch31 : MaskMap := (nd ixBranch15 5091844993 214 ixBranch30)
private def indexMap := ixBranch31
abbrev children := JointSearch.Arm4111.arcs.get
private theorem consRow {f : ℕ→ℕ→Bool} {l r : MaskMap} {v m : ℕ} (hl : Rows f l=true) (hm : f v m=true) (hr : Rows f r=true) : Rows f (.node l v m r)=true := by simp only [Rows,hl,hm,hr,Bool.and_self]
theorem projected100000000 : (pool100000000.map Label.value) = JointSearch.Arm4111.cutPool 100000000 := by decide +kernel
theorem nodup100000000 : (pool100000000.map Label.value).Nodup := by
  have ord : (pool100000000.map Label.value).IsChain (·<·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp ord).imp (fun h => Nat.ne_of_lt h)
private theorem index100000000 : indexed pool100000000 indexMap = true := by decide +kernel
private theorem above100000000row63487 : aboveRow pool100000000 children indexMap 63487 32768=true := by decide +kernel
private theorem above100000000row4111 : aboveRow pool100000000 children indexMap 4111 127670064437530555589248=true := by decide +kernel
private theorem above100000000row19 : aboveRow pool100000000 children indexMap 19 2267625679072030284206152=true := by decide +kernel
private theorem above100000000row5 : aboveRow pool100000000 children indexMap 5 2267625679072030284206154=true := by decide +kernel
private theorem above100000000row3 : aboveRow pool100000000 children indexMap 3 2267625679072030284206155=true := by decide +kernel
private theorem above100000000row7 : aboveRow pool100000000 children indexMap 7 151116592301836532187172=true := by decide +kernel
private theorem above100000000row223 : aboveRow pool100000000 children indexMap 223 151116592301836532187168=true := by decide +kernel
private theorem above100000000row31 : aboveRow pool100000000 children indexMap 31 925321000430775551967248=true := by decide +kernel
private theorem above100000000row607 : aboveRow pool100000000 children indexMap 607 2267625679072030284206144=true := by decide +kernel
private theorem above100000000row16447 : aboveRow pool100000000 children indexMap 16447 2314850208602654720=true := by decide +kernel
private theorem above100000000row8221 : aboveRow pool100000000 children indexMap 8221 127669920321380407050752=true := by decide +kernel
private theorem above100000000row8191 : aboveRow pool100000000 children indexMap 8191 1218638628506187597056=true := by decide +kernel
private theorem above100000000row16381 : aboveRow pool100000000 children indexMap 16381 38046972601979372544=true := by decide +kernel
private theorem above100000000row32887 : aboveRow pool100000000 children indexMap 32887 8192=true := by decide +kernel
private theorem above100000000row19423 : aboveRow pool100000000 children indexMap 19423 1511157562766254806274048=true := by decide +kernel
private theorem above100000000row37633 : aboveRow pool100000000 children indexMap 37633 605348353522852645847040=true := by decide +kernel
private theorem above100000000row524287 : aboveRow pool100000000 children indexMap 524287 9259400834427387904=true := by decide +kernel
private theorem above100000000row263071 : aboveRow pool100000000 children indexMap 263071 51964482563641776799744=true := by decide +kernel
private theorem above100000000row253951 : aboveRow pool100000000 children indexMap 253951 2365797462927068102656=true := by decide +kernel
private theorem above100000000row131071 : aboveRow pool100000000 children indexMap 131071 18963254034807197335552=true := by decide +kernel
private theorem above100000000row262111 : aboveRow pool100000000 children indexMap 262111 8912896=true := by decide +kernel
private theorem above100000000row507901 : aboveRow pool100000000 children indexMap 507901 4194304=true := by decide +kernel
private theorem above100000000row263167 : aboveRow pool100000000 children indexMap 263167 18014398511579136=true := by decide +kernel
private theorem above100000000row524221 : aboveRow pool100000000 children indexMap 524221 8388608=true := by decide +kernel
private theorem above100000000row1048573 : aboveRow pool100000000 children indexMap 1048573 536870912=true := by decide +kernel
private theorem above100000000row602143 : aboveRow pool100000000 children indexMap 602143 67108864=true := by decide +kernel
private theorem above100000000row528391 : aboveRow pool100000000 children indexMap 528391 33554432=true := by decide +kernel
private theorem above100000000row1048447 : aboveRow pool100000000 children indexMap 1048447 1180591620719827222528=true := by decide +kernel
private theorem above100000000row2113567 : aboveRow pool100000000 children indexMap 2113567 8589934592=true := by decide +kernel
private theorem above100000000row1052287 : aboveRow pool100000000 children indexMap 1052287 1073741824=true := by decide +kernel
private theorem aboveOK100000000 : Rows (aboveRow pool100000000 children indexMap) above100000000=true := (consRow (consRow (consRow (consRow (consRow rfl above100000000row3 rfl) above100000000row5 (consRow rfl above100000000row7 rfl)) above100000000row19 (consRow (consRow rfl above100000000row31 rfl) above100000000row223 (consRow rfl above100000000row607 rfl))) above100000000row4111 (consRow (consRow (consRow rfl above100000000row8191 rfl) above100000000row8221 (consRow rfl above100000000row16381 rfl)) above100000000row16447 (consRow (consRow rfl above100000000row19423 rfl) above100000000row32887 (consRow rfl above100000000row37633 rfl)))) above100000000row63487 (consRow (consRow (consRow (consRow rfl above100000000row131071 rfl) above100000000row253951 (consRow rfl above100000000row262111 rfl)) above100000000row263071 (consRow (consRow rfl above100000000row263167 rfl) above100000000row507901 (consRow rfl above100000000row524221 rfl))) above100000000row524287 (consRow (consRow (consRow rfl above100000000row528391 rfl) above100000000row602143 (consRow rfl above100000000row1048447 rfl)) above100000000row1048573 (consRow (consRow rfl above100000000row1052287 rfl) above100000000row2113567 rfl))))
theorem above100000000_sound {X : Finset ℕ} (listed : ∀p∈X,p∈pool100000000.map Label.value)
    (closed : ∀p∈X,∀c∈children p,c∈X) {v : ℕ} {p : Label} (pm : p∈pool100000000)
    (hp : p.value∈X) (hit : (above100000000.get v).testBit p.index=true) : v∈X :=
  JointListedMask.above index100000000 aboveOK100000000 listed closed pm hp hit
#print axioms above100000000_sound
private theorem clash100000000row63487 : clashRow pool100000000 children indexMap 63487 925321000430775551934464=true := by decide +kernel
private theorem clash100000000row607 : clashRow pool100000000 children indexMap 607 0=true := by decide +kernel
private theorem clash100000000row19 : clashRow pool100000000 children indexMap 19 0=true := by decide +kernel
private theorem clash100000000row5 : clashRow pool100000000 children indexMap 5 0=true := by decide +kernel
private theorem clash100000000row3 : clashRow pool100000000 children indexMap 3 0=true := by decide +kernel
private theorem clash100000000row7 : clashRow pool100000000 children indexMap 7 0=true := by decide +kernel
private theorem clash100000000row223 : clashRow pool100000000 children indexMap 223 0=true := by decide +kernel
private theorem clash100000000row31 : clashRow pool100000000 children indexMap 31 0=true := by decide +kernel
private theorem clash100000000row16447 : clashRow pool100000000 children indexMap 16447 0=true := by decide +kernel
private theorem clash100000000row8191 : clashRow pool100000000 children indexMap 8191 0=true := by decide +kernel
private theorem clash100000000row4111 : clashRow pool100000000 children indexMap 4111 0=true := by decide +kernel
private theorem clash100000000row8221 : clashRow pool100000000 children indexMap 8221 75558007842064471957504=true := by decide +kernel
private theorem clash100000000row32887 : clashRow pool100000000 children indexMap 32887 127670064437530555580928=true := by decide +kernel
private theorem clash100000000row19423 : clashRow pool100000000 children indexMap 19423 1965393935920404652638208=true := by decide +kernel
private theorem clash100000000row524221 : clashRow pool100000000 children indexMap 524221 0=true := by decide +kernel
private theorem clash100000000row263071 : clashRow pool100000000 children indexMap 263071 75705437757738630250496=true := by decide +kernel
private theorem clash100000000row253951 : clashRow pool100000000 children indexMap 253951 922955203249323460575232=true := by decide +kernel
private theorem clash100000000row131071 : clashRow pool100000000 children indexMap 131071 0=true := by decide +kernel
private theorem clash100000000row262111 : clashRow pool100000000 children indexMap 262111 1218638628506178683904=true := by decide +kernel
private theorem clash100000000row507901 : clashRow pool100000000 children indexMap 507901 2365797462927063646208=true := by decide +kernel
private theorem clash100000000row263167 : clashRow pool100000000 children indexMap 263167 0=true := by decide +kernel
private theorem clash100000000row602143 : clashRow pool100000000 children indexMap 602143 2285366871076295762432000=true := by decide +kernel
private theorem clash100000000row528391 : clashRow pool100000000 children indexMap 528391 0=true := by decide +kernel
private theorem clash100000000row524287 : clashRow pool100000000 children indexMap 524287 0=true := by decide +kernel
private theorem clash100000000row1048573 : clashRow pool100000000 children indexMap 1048573 9259400833873739776=true := by decide +kernel
private theorem clash100000000row1048447 : clashRow pool100000000 children indexMap 1048447 38047007786360374272=true := by decide +kernel
private theorem clashOK100000000 : Rows (clashRow pool100000000 children indexMap) clash100000000=true := (consRow (consRow (consRow (consRow (consRow rfl clash100000000row3 rfl) clash100000000row5 (consRow rfl clash100000000row7 rfl)) clash100000000row19 (consRow (consRow rfl clash100000000row31 rfl) clash100000000row223 rfl)) clash100000000row607 (consRow (consRow (consRow rfl clash100000000row4111 rfl) clash100000000row8191 (consRow rfl clash100000000row8221 rfl)) clash100000000row16447 (consRow (consRow rfl clash100000000row19423 rfl) clash100000000row32887 rfl))) clash100000000row63487 (consRow (consRow (consRow (consRow rfl clash100000000row131071 rfl) clash100000000row253951 (consRow rfl clash100000000row262111 rfl)) clash100000000row263071 (consRow (consRow rfl clash100000000row263167 rfl) clash100000000row507901 rfl)) clash100000000row524221 (consRow (consRow (consRow rfl clash100000000row524287 rfl) clash100000000row528391 rfl) clash100000000row602143 (consRow (consRow rfl clash100000000row1048447 rfl) clash100000000row1048573 rfl))))
theorem clash100000000_sound {X Y : Finset ℕ} (listed : ∀p∈Y,p∈pool100000000.map Label.value)
    (closed : ∀p∈Y,∀c∈children p,c∈Y) (unique : ∀a∈X,∀b∈Y,∀c∈children a,c∈children b → a=b)
    {v : ℕ} {p : Label} (pm : p∈pool100000000) (hv : v∈X) (hp : p.value∈Y)
    (hit : (clash100000000.get v).testBit p.index=true) : False :=
  JointListedMask.clash index100000000 clashOK100000000 listed closed unique pm hv hp hit
#print axioms clash100000000_sound
#print axioms projected100000000
#print axioms nodup100000000
theorem projected100000000000 : (pool100000000000.map Label.value) = JointSearch.Arm4111.cutPool 100000000000 := by decide +kernel
theorem nodup100000000000 : (pool100000000000.map Label.value).Nodup := by
  have ord : (pool100000000000.map Label.value).IsChain (·<·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp ord).imp (fun h => Nat.ne_of_lt h)
private theorem index100000000000 : indexed pool100000000000 indexMap = true := by decide +kernel
private theorem above100000000000row262111 : aboveRow pool100000000000 children indexMap 262111 1322122024494083474890508959533182545686894816607392241221340784153051018375360186278551358525231821081870999804605255647232=true := by decide +kernel
private theorem above100000000000row8221 : aboveRow pool100000000000 children indexMap 8221 10773795836479272267680493234520670655215940921633255735060445610303090992626913704101313927220241149229190721393430524592640=true := by decide +kernel
private theorem above100000000000row31 : aboveRow pool100000000000 children indexMap 31 521906001620640109026104678038872589397099985717099588146993339252616035055004372132917935070311463467901831165393212609164263440=true := by decide +kernel
private theorem above100000000000row7 : aboveRow pool100000000000 children indexMap 7 1354091004262269599876235912794790097005310779494565146099564475584765394755035743702735649956191457566205505448761675074240548=true := by decide +kernel
private theorem above100000000000row5 : aboveRow pool100000000000 children indexMap 5 1386334764912597968521380543064538226347926781136261538482355484163568158312405757137264464617819936049726919418446578740174671946=true := by decide +kernel
private theorem above100000000000row3 : aboveRow pool100000000000 children indexMap 3 1386334764912597968521380543064538226347926781136261538482355484163568158312405757137264464617819936049726919418446578740174671947=true := by decide +kernel
private theorem above100000000000row19 : aboveRow pool100000000000 children indexMap 19 1386334764912597968521380543064538226347926781136261538482355484163568158312405757137264464617819936049726919418446578740174671944=true := by decide +kernel
private theorem above100000000000row4111 : aboveRow pool100000000000 children indexMap 4111 24379982345319561321885489352308909288399129110599921105006756504812857394962355257380522018805129793226289956379403653242430080=true := by decide +kernel
private theorem above100000000000row607 : aboveRow pool100000000000 children indexMap 607 1386334764912597968521380543064538226347926781136261538482355484163568158312405757137264464617819936049726919418446578740174671936=true := by decide +kernel
private theorem above100000000000row223 : aboveRow pool100000000000 children indexMap 223 1354091004262269599876235912794790097005310779494565146099564475584765394755035743702735649956191457566205505448761675074240544=true := by decide +kernel
private theorem above100000000000row8191 : aboveRow pool100000000000 children indexMap 8191 679321548670044801457399477519394177659029755688221794019520234829587260175360727599972856345853516938079415254000104070710528=true := by decide +kernel
private theorem above100000000000row63487 : aboveRow pool100000000000 children indexMap 63487 2644223894861997567396856823359233624409805039155077865092334257936676903345428106090264471104868699882228035950579971817472=true := by decide +kernel
private theorem above100000000000row19423 : aboveRow pool100000000000 children indexMap 19423 105877450978713025530225428740165882094952566501571877913859757895225493298988084007271898494970549966303935119346421585984753664=true := by decide +kernel
private theorem above100000000000row16447 : aboveRow pool100000000000 children indexMap 16447 763630712980819409763098970600920663224777608330234073524933929365096858351041960526934149438657339202915049510287199131672774656=true := by decide +kernel
private theorem above100000000000row16381 : aboveRow pool100000000000 children indexMap 16381 677582368071570448608739770597449246767542265033769515663274210531958510844543464367118269036289164271835705153041704536769536=true := by decide +kernel
private theorem above100000000000row32887 : aboveRow pool100000000000 children indexMap 32887 2707685248164858261307188445374273506750320568413755671980945843073060095617134756336461338151848292416709316455315614373781504=true := by decide +kernel
private theorem above100000000000row155383 : aboveRow pool100000000000 children indexMap 155383 10833385216534596444531592828446277167747828336298153689605426287942502272954804874690359849714228203154674934857806275846209536=true := by decide +kernel
private theorem above100000000000row131071 : aboveRow pool100000000000 children indexMap 131071 5890757544010234508306155691183269776918020711654142218034597536005319892045797627839587863340608643513089368550535135232=true := by decide +kernel
private theorem above100000000000row253951 : aboveRow pool100000000000 children indexMap 253951 41372125745475041259620725818908027674860574870389845017230364250361024812962301477322335896870660205067896862097539072=true := by decide +kernel
private theorem above100000000000row2096893 : aboveRow pool100000000000 children indexMap 2096893 374144419156711147709180424492221906598232919638016=true := by decide +kernel
private theorem above100000000000row528391 : aboveRow pool100000000000 children indexMap 528391 497323236409786642155382248146820840112148163896037476081958572862822682995709840457728=true := by decide +kernel
private theorem above100000000000row524221 : aboveRow pool100000000000 children indexMap 524221 10086913586276986678343467640466030085450677020551257710127950312511495789853846592963364077954915934363893010343657472=true := by decide +kernel
private theorem above100000000000row507901 : aboveRow pool100000000000 children indexMap 507901 30354201441082230703890916804416960963185823063809288891336931994611679650125971456=true := by decide +kernel
private theorem above100000000000row263167 : aboveRow pool100000000000 children indexMap 263167 11169206813180104480188874985754216144336389187352584770704600888098738468880227716364052717799682655634360408267712395399397376=true := by decide +kernel
private theorem above100000000000row524287 : aboveRow pool100000000000 children indexMap 524287 5288447750937654826172210136039287439199011272748169503188742694254357596370727188280957113075422599609555732875664676618240=true := by decide +kernel
private theorem above100000000000row1048447 : aboveRow pool100000000000 children indexMap 1048447 1174271291386916613944740298394668521639084431685582058000397224389663589248871152338332324931848319090556928=true := by decide +kernel
private theorem above100000000000row1019713 : aboveRow pool100000000000 children indexMap 1019713 42307587203640728256993835734930641805010898314725668004102171476115253369886055303927900547804323708587008316628374971744256=true := by decide +kernel
private theorem above100000000000row1048573 : aboveRow pool100000000000 children indexMap 1048573 5288447750321989085183215303014514861193891982452645940134680250490594071090697445119734543441606493277760046216471507894272=true := by decide +kernel
private theorem above100000000000row16252861 : aboveRow pool100000000000 children indexMap 16252861 509258994083621521567111422102344540262867098416484062659035112338595324943085976359534592=true := by decide +kernel
private theorem above100000000000row4226107 : aboveRow pool100000000000 children indexMap 4226107 20657999024695268717247353376024094994637646342633788103066524018999409722926401667771844555516683033089421820936662810624=true := by decide +kernel
private theorem above100000000000row4194271 : aboveRow pool100000000000 children indexMap 4194271 645562469526424232579527459456531929776953691057089337604719446087544672386223481046984632208748461568455844523365367808=true := by decide +kernel
private theorem above100000000000row2113567 : aboveRow pool100000000000 children indexMap 2113567 86645927941275464361825443254505541524963394138147034434240735187771512553042983869548057129564267897214275415155713116989292544=true := by decide +kernel
private theorem above100000000000row8126431 : aboveRow pool100000000000 children indexMap 8126431 709236111535100626914648084703350006658445532059459248701802978400847186015131958698439128312023050085993604716691456=true := by decide +kernel
private theorem above100000000000row16842751 : aboveRow pool100000000000 children indexMap 16842751 4271974071841820164790043633194987326503450242625493132758897694082461900899733623775420370386944=true := by decide +kernel
private theorem above100000000000row16777183 : aboveRow pool100000000000 children indexMap 16777183 1569275433846670190958947355801916604025624889913027592192=true := by decide +kernel
private theorem above100000000000row16904431 : aboveRow pool100000000000 children indexMap 16904431 286687344086655227313279743892564340372824945059859665041356839486900136454446380846855748861158597066752=true := by decide +kernel
private theorem aboveOK100000000000 : Rows (aboveRow pool100000000000 children indexMap) above100000000000=true := (consRow (consRow (consRow (consRow (consRow (consRow rfl above100000000000row3 rfl) above100000000000row5 rfl) above100000000000row7 (consRow rfl above100000000000row19 rfl)) above100000000000row31 (consRow (consRow (consRow rfl above100000000000row223 rfl) above100000000000row607 rfl) above100000000000row4111 (consRow rfl above100000000000row8191 rfl))) above100000000000row8221 (consRow (consRow (consRow (consRow rfl above100000000000row16381 rfl) above100000000000row16447 rfl) above100000000000row19423 (consRow rfl above100000000000row32887 rfl)) above100000000000row63487 (consRow (consRow rfl above100000000000row131071 rfl) above100000000000row155383 (consRow rfl above100000000000row253951 rfl)))) above100000000000row262111 (consRow (consRow (consRow (consRow (consRow rfl above100000000000row263167 rfl) above100000000000row507901 rfl) above100000000000row524221 (consRow rfl above100000000000row524287 rfl)) above100000000000row528391 (consRow (consRow rfl above100000000000row1019713 rfl) above100000000000row1048447 (consRow rfl above100000000000row1048573 rfl))) above100000000000row2096893 (consRow (consRow (consRow (consRow rfl above100000000000row2113567 rfl) above100000000000row4194271 rfl) above100000000000row4226107 (consRow rfl above100000000000row8126431 rfl)) above100000000000row16252861 (consRow (consRow rfl above100000000000row16777183 rfl) above100000000000row16842751 (consRow rfl above100000000000row16904431 rfl)))))
theorem above100000000000_sound {X : Finset ℕ} (listed : ∀p∈X,p∈pool100000000000.map Label.value)
    (closed : ∀p∈X,∀c∈children p,c∈X) {v : ℕ} {p : Label} (pm : p∈pool100000000000)
    (hp : p.value∈X) (hit : (above100000000000.get v).testBit p.index=true) : v∈X :=
  JointListedMask.above index100000000000 aboveOK100000000000 listed closed pm hp hit
#print axioms above100000000000_sound
private theorem clash100000000000row263167 : clashRow pool100000000000 children indexMap 263167 0=true := by decide +kernel
private theorem clash100000000000row8191 : clashRow pool100000000000 children indexMap 8191 0=true := by decide +kernel
private theorem clash100000000000row31 : clashRow pool100000000000 children indexMap 31 0=true := by decide +kernel
private theorem clash100000000000row7 : clashRow pool100000000000 children indexMap 7 0=true := by decide +kernel
private theorem clash100000000000row5 : clashRow pool100000000000 children indexMap 5 0=true := by decide +kernel
private theorem clash100000000000row3 : clashRow pool100000000000 children indexMap 3 0=true := by decide +kernel
private theorem clash100000000000row19 : clashRow pool100000000000 children indexMap 19 0=true := by decide +kernel
private theorem clash100000000000row607 : clashRow pool100000000000 children indexMap 607 0=true := by decide +kernel
private theorem clash100000000000row223 : clashRow pool100000000000 children indexMap 223 0=true := by decide +kernel
private theorem clash100000000000row4111 : clashRow pool100000000000 children indexMap 4111 0=true := by decide +kernel
private theorem clash100000000000row131071 : clashRow pool100000000000 children indexMap 131071 0=true := by decide +kernel
private theorem clash100000000000row16447 : clashRow pool100000000000 children indexMap 16447 0=true := by decide +kernel
private theorem clash100000000000row16381 : clashRow pool100000000000 children indexMap 16381 1739180598474352848659706921944930891487490654452278797957790492237385930112411780111887845282059130630711399599252101922816=true := by decide +kernel
private theorem clash100000000000row19423 : clashRow pool100000000000 children indexMap 19423 1280457313933884950205877928605588049532406364702726062475431475159422697438673919861715298016725531312489352335210755204103290880=true := by decide +kernel
private theorem clash100000000000row253951 : clashRow pool100000000000 children indexMap 253951 521906001579662003342593581571579708734641801548199732753100533544853681975391222008661648271749046457428104838977325369477087232=true := by decide +kernel
private theorem clash100000000000row155383 : clashRow pool100000000000 children indexMap 155383 95044065762178429085693835911719604927204738165273724224254331607282991026033279132581538645256321763149260184488615310138540032=true := by decide +kernel
private theorem clash100000000000row262111 : clashRow pool100000000000 children indexMap 262111 677999426645550717982508968559860995113342860871614401778298894045434209156985367413694304987328285116997544254195498815063040=true := by decide +kernel
private theorem clash100000000000row2096893 : clashRow pool100000000000 children indexMap 2096893 1174271291386916613944740298394668521639084431685582058000023079970506878101161971913840103025250085902483456=true := by decide +kernel
private theorem clash100000000000row528391 : clashRow pool100000000000 children indexMap 528391 0=true := by decide +kernel
private theorem clash100000000000row524221 : clashRow pool100000000000 children indexMap 524221 1322111937580497197903830616065542079656809365930371689963630656202738506879570332431958395161153866165936635911594911465472=true := by decide +kernel
private theorem clash100000000000row507901 : clashRow pool100000000000 children indexMap 507901 41372125745475041259620725818908027644506373429307614313339447445944063849776478413513047005533728210456217211971305472=true := by decide +kernel
private theorem clash100000000000row524287 : clashRow pool100000000000 children indexMap 524287 0=true := by decide +kernel
private theorem clash100000000000row1048447 : clashRow pool100000000000 children indexMap 1048447 679321548670044800283128186132477563714289457293553272380435803144005202174963503210309267096982364599747090322151784980153344=true := by decide +kernel
private theorem clash100000000000row1019713 : clashRow pool100000000000 children indexMap 1019713 1285430945636208557402308777595315458825393637725714544516229098544610113490350412157649822840738038973027718208128942401590181888=true := by decide +kernel
private theorem clash100000000000row1048573 : clashRow pool100000000000 children indexMap 1048573 615665740988994833024772578005119290295523563054062443763763525280029743161222569633816106331795686659193151946752=true := by decide +kernel
private theorem clash100000000000row8126431 : clashRow pool100000000000 children indexMap 8126431 40662889633939940632706077734204677668202129338330385768528561271960177626947169518623896768558637154981903257380585472=true := by decide +kernel
private theorem clash100000000000row4194271 : clashRow pool100000000000 children indexMap 4194271 5245195074483810275726628231726737847141067020597052880429878089917775219659574146792603231131860181944633524027169701888=true := by decide +kernel
private theorem clash100000000000row2113567 : clashRow pool100000000000 children indexMap 2113567 0=true := by decide +kernel
private theorem clash100000000000row4226107 : clashRow pool100000000000 children indexMap 4226107 24379982345319561321885489352308909288399129110599921105006756083563690720733608465708411284123400517645908354182958498559566336=true := by decide +kernel
private theorem clash100000000000row16777183 : clashRow pool100000000000 children indexMap 16777183 5288447750937654826172210136039287439199011272748169503188742694252788320936880518089998165719620683005530107985751632248832=true := by decide +kernel
private theorem clash100000000000row16252861 : clashRow pool100000000000 children indexMap 16252861 709236111535100626914648084194091012574824010492347826599458438137980087598647896039404015973427725142905429333901312=true := by decide +kernel
private theorem clash100000000000row16842751 : clashRow pool100000000000 children indexMap 16842751 0=true := by decide +kernel
private theorem clashOK100000000000 : Rows (clashRow pool100000000000 children indexMap) clash100000000000=true := (consRow (consRow (consRow (consRow (consRow (consRow rfl clash100000000000row3 rfl) clash100000000000row5 rfl) clash100000000000row7 (consRow rfl clash100000000000row19 rfl)) clash100000000000row31 (consRow (consRow rfl clash100000000000row223 rfl) clash100000000000row607 (consRow rfl clash100000000000row4111 rfl))) clash100000000000row8191 (consRow (consRow (consRow rfl clash100000000000row16381 rfl) clash100000000000row16447 (consRow rfl clash100000000000row19423 rfl)) clash100000000000row131071 (consRow (consRow rfl clash100000000000row155383 rfl) clash100000000000row253951 (consRow rfl clash100000000000row262111 rfl)))) clash100000000000row263167 (consRow (consRow (consRow (consRow rfl clash100000000000row507901 rfl) clash100000000000row524221 (consRow rfl clash100000000000row524287 rfl)) clash100000000000row528391 (consRow (consRow rfl clash100000000000row1019713 rfl) clash100000000000row1048447 (consRow rfl clash100000000000row1048573 rfl))) clash100000000000row2096893 (consRow (consRow (consRow rfl clash100000000000row2113567 rfl) clash100000000000row4194271 (consRow rfl clash100000000000row4226107 rfl)) clash100000000000row8126431 (consRow (consRow rfl clash100000000000row16252861 rfl) clash100000000000row16777183 (consRow rfl clash100000000000row16842751 rfl)))))
theorem clash100000000000_sound {X Y : Finset ℕ} (listed : ∀p∈Y,p∈pool100000000000.map Label.value)
    (closed : ∀p∈Y,∀c∈children p,c∈Y) (unique : ∀a∈X,∀b∈Y,∀c∈children a,c∈children b → a=b)
    {v : ℕ} {p : Label} (pm : p∈pool100000000000) (hv : v∈X) (hp : p.value∈Y)
    (hit : (clash100000000000.get v).testBit p.index=true) : False :=
  JointListedMask.clash index100000000000 clashOK100000000000 listed closed unique pm hv hp hit
#print axioms clash100000000000_sound
#print axioms projected100000000000
#print axioms nodup100000000000
end JointListed4111


/- Eliminate every surviving index of the 3967 branch from its integer balance. -/
namespace JointSearch.Arm3967
open Finset JointOuterInventory JointListKernel
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private theorem chains : ∀g∈groups,linked g=true := by decide +kernel
private theorem inside : ∀g∈groups,∀p∈g,p∈mandatoryCore .split3967 ∧ p≤5000 := by decide +kernel

private theorem widenIndex391 (s : Bool) :
    ((Case3967.input391.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 391-radius else ratio 391-radius) ∧
    (if s then 2/ratio 391+radius else ratio 391+radius) ≤ ((Case3967.input391.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 391≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex577 (s : Bool) :
    ((Case3967.input577.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 577-radius else ratio 577-radius) ∧
    (if s then 2/ratio 577+radius else ratio 577+radius) ≤ ((Case3967.input577.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 577≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex889 (s : Bool) :
    ((Case3967.input889.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 889-radius else ratio 889-radius) ∧
    (if s then 2/ratio 889+radius else ratio 889+radius) ≤ ((Case3967.input889.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 889≤1024)]
  cases s <;> decide +kernel

theorem no_integer_window {a e : ℕ} {P : Finset ℕ} (pp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : mandatoryCore .split3967⊆P) : ¬RepeatedSource257.HasLayerTenWindow P := by
  intro h
  obtain ⟨T,_,disj,all,closed,edge,D,dl,du,window⟩ := orient_window h (fun p hp=>(pp p hp).1.pos)
  let F := fibreSide P T
  let X (t : ℕ) (s : Bool) := (F s).filter (·≤t)
  have assign (t : ℕ) (ht : 5000≤t) : ∀g∈groups,∃s,∀p∈g,p∈X t s := by
    intro g hg
    exact component_assignment t (chains g hg) (fun p hp=>⟨mandatory (inside g hg p hp).1,
      (inside g hg p hp).2.trans ht⟩) edge
  have af : ∀g∈groups,∃s,∀p∈g,p∈F s := by
    intro g hg
    obtain ⟨s,hs⟩ := assign 5000 le_rfl g hg
    exact ⟨s,fun p hp=>(mem_filter.mp (hs p hp)).1⟩
  have ds := candidates dl du (plausible_of_assignment groups mass_rows af (window false).2 (window true).2)
  simp only [remaining,JointNatScreen.rem3967,List.mem_cons,List.not_mem_nil,or_false] at ds
  have inventory (t : ℕ) (ht : t≤(data .split3967).T) : ∀p∈P,p≤t → p∈cutPool t := by
    simpa only [cutPool,pool_eq,atCut] using balance_coverage .split3967 pp bal mandatory ht
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pp p hp).1,(pp p hp).2.1⟩
  have core (q : ℕ) (pr : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary core bal
  have down (t : ℕ) (s : Bool) : ∀p∈X t s,∀c∈arcs.get p,c∈X t s := by
    intro p hp q hq
    obtain ⟨pf,cut⟩ := mem_filter.mp hp
    obtain ⟨pr,q2,q257,small,dv⟩ := edge_prime p q hq
    have qp := shift q pr q2 (by simpa using q257) p (all s pf) dv
    exact mem_filter.mpr ⟨closed s p pf q qp dv,small.trans cut⟩
  have unique (t : ℕ) (s r : Bool) : ∀v∈X t s,∀p∈X t r,∀c∈arcs.get v,c∈arcs.get p → v=p := by
    intro v hv p hp c hc hd
    obtain ⟨pr,c2,cz,_,cv⟩ := edge_prime v c hc
    exact uniq c pr c2 (by simpa using cz) v (all s (mem_filter.mp hv).1) p
      (all r (mem_filter.mp hp).1) cv (edge_prime p c hd).2.2.2.2
  have listed100000000 : ∀p∈P,p≤100000000 → p∈Case3967.pool100000000.map Label.value := by
    rw [JointListed3967.projected100000000]
    exact inventory 100000000 (by decide)
  have ls100000000 (s : Bool) : ∀p∈X 100000000 s,p∈Case3967.pool100000000.map Label.value :=
    fun p hp=>listed100000000 p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have listed100000000000 : ∀p∈P,p≤100000000000 → p∈Case3967.pool100000000000.map Label.value := by
    rw [JointListed3967.projected100000000000]
    exact inventory 100000000000 (by decide)
  have ls100000000000 (s : Bool) : ∀p∈X 100000000000 s,p∈Case3967.pool100000000000.map Label.value :=
    fun p hp=>listed100000000000 p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  rcases ds with rfl | rfl | rfl
  · apply ListEuler.reject (I:=Case3967.input391) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case3967.trace391 Case3967.accepted391
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex391 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex391 s).2⟩
    · intro s v l hl hit here
      exact JointListed3967.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed3967.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case3967.input577) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000000 _ groups Case3967.trace577 Case3967.accepted577
      (assign 100000000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex577 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex577 s).2⟩
    · intro s v l hl hit here
      exact JointListed3967.above100000000000_sound (ls100000000000 s) (down 100000000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed3967.clash100000000000_sound (ls100000000000 r) (down 100000000000 r) (unique 100000000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case3967.input889) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case3967.trace889 Case3967.accepted889
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex889 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex889 s).2⟩
    · intro s v l hl hit here
      exact JointListed3967.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed3967.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
#print axioms no_integer_window
end JointSearch.Arm3967


/- Eliminate every surviving index of the 4111 branch from its integer balance. -/
namespace JointSearch.Arm4111
open Finset JointOuterInventory JointListKernel
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private theorem chains : ∀g∈groups,linked g=true := by decide +kernel
private theorem inside : ∀g∈groups,∀p∈g,p∈mandatoryCore .split4111 ∧ p≤5000 := by decide +kernel

private theorem widenIndex186 (s : Bool) :
    ((Case4111.input186.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 186-radius else ratio 186-radius) ∧
    (if s then 2/ratio 186+radius else ratio 186+radius) ≤ ((Case4111.input186.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 186≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex312 (s : Bool) :
    ((Case4111.input312.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 312-radius else ratio 312-radius) ∧
    (if s then 2/ratio 312+radius else ratio 312+radius) ≤ ((Case4111.input312.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 312≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex391 (s : Bool) :
    ((Case4111.input391.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 391-radius else ratio 391-radius) ∧
    (if s then 2/ratio 391+radius else ratio 391+radius) ≤ ((Case4111.input391.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 391≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex577 (s : Bool) :
    ((Case4111.input577.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 577-radius else ratio 577-radius) ∧
    (if s then 2/ratio 577+radius else ratio 577+radius) ≤ ((Case4111.input577.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 577≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex703 (s : Bool) :
    ((Case4111.input703.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 703-radius else ratio 703-radius) ∧
    (if s then 2/ratio 703+radius else ratio 703+radius) ≤ ((Case4111.input703.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 703≤1024)]
  cases s <;> decide +kernel

private theorem widenIndex889 (s : Bool) :
    ((Case4111.input889.low s : ℕ):ℚ)/windowscale ≤ (if s then 2/ratio 889-radius else ratio 889-radius) ∧
    (if s then 2/ratio 889+radius else ratio 889+radius) ≤ ((Case4111.input889.high s : ℕ):ℚ)/windowscale := by
  unfold ratio
  rw [normalize_log (by decide : 889≤1024)]
  cases s <;> decide +kernel

theorem no_integer_window {a e : ℕ} {P : Finset ℕ} (pp : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (mandatory : mandatoryCore .split4111⊆P) : ¬RepeatedSource257.HasLayerTenWindow P := by
  intro h
  obtain ⟨T,_,disj,all,closed,edge,D,dl,du,window⟩ := orient_window h (fun p hp=>(pp p hp).1.pos)
  let F := fibreSide P T
  let X (t : ℕ) (s : Bool) := (F s).filter (·≤t)
  have assign (t : ℕ) (ht : 5000≤t) : ∀g∈groups,∃s,∀p∈g,p∈X t s := by
    intro g hg
    exact component_assignment t (chains g hg) (fun p hp=>⟨mandatory (inside g hg p hp).1,
      (inside g hg p hp).2.trans ht⟩) edge
  have af : ∀g∈groups,∃s,∀p∈g,p∈F s := by
    intro g hg
    obtain ⟨s,hs⟩ := assign 5000 le_rfl g hg
    exact ⟨s,fun p hp=>(mem_filter.mp (hs p hp)).1⟩
  have ds := candidates dl du (plausible_of_assignment groups mass_rows af (window false).2 (window true).2)
  simp only [remaining,JointNatScreen.rem4111,List.mem_cons,List.not_mem_nil,or_false] at ds
  have inventory (t : ℕ) (ht : t≤(data .split4111).T) : ∀p∈P,p≤t → p∈cutPool t := by
    simpa only [cutPool,pool_eq,atCut] using balance_coverage .split4111 pp bal mandatory ht
  have ordinary : ∀p∈P,p.Prime ∧ p≠2 := fun p hp=>⟨(pp p hp).1,(pp p hp).2.1⟩
  have core (q : ℕ) (pr : q.Prime) (dv : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp (pr.dvd_of_dvd_pow dv))
  obtain ⟨shift,_,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts ordinary core bal
  have down (t : ℕ) (s : Bool) : ∀p∈X t s,∀c∈arcs.get p,c∈X t s := by
    intro p hp q hq
    obtain ⟨pf,cut⟩ := mem_filter.mp hp
    obtain ⟨pr,q2,q257,small,dv⟩ := edge_prime p q hq
    have qp := shift q pr q2 (by simpa using q257) p (all s pf) dv
    exact mem_filter.mpr ⟨closed s p pf q qp dv,small.trans cut⟩
  have unique (t : ℕ) (s r : Bool) : ∀v∈X t s,∀p∈X t r,∀c∈arcs.get v,c∈arcs.get p → v=p := by
    intro v hv p hp c hc hd
    obtain ⟨pr,c2,cz,_,cv⟩ := edge_prime v c hc
    exact uniq c pr c2 (by simpa using cz) v (all s (mem_filter.mp hv).1) p
      (all r (mem_filter.mp hp).1) cv (edge_prime p c hd).2.2.2.2
  have listed100000000 : ∀p∈P,p≤100000000 → p∈Case4111.pool100000000.map Label.value := by
    rw [JointListed4111.projected100000000]
    exact inventory 100000000 (by decide)
  have ls100000000 (s : Bool) : ∀p∈X 100000000 s,p∈Case4111.pool100000000.map Label.value :=
    fun p hp=>listed100000000 p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have listed100000000000 : ∀p∈P,p≤100000000000 → p∈Case4111.pool100000000000.map Label.value := by
    rw [JointListed4111.projected100000000000]
    exact inventory 100000000000 (by decide)
  have ls100000000000 (s : Bool) : ∀p∈X 100000000000 s,p∈Case4111.pool100000000000.map Label.value :=
    fun p hp=>listed100000000000 p (all s (mem_filter.mp hp).1) (mem_filter.mp hp).2
  rcases ds with rfl | rfl | rfl | rfl | rfl | rfl
  · apply ListEuler.reject (I:=Case4111.input186) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000000 _ groups Case4111.trace186 Case4111.accepted186
      (assign 100000000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex186 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex186 s).2⟩
    · intro s v l hl hit here
      exact JointListed4111.above100000000000_sound (ls100000000000 s) (down 100000000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed4111.clash100000000000_sound (ls100000000000 r) (down 100000000000 r) (unique 100000000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case4111.input312) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case4111.trace312 Case4111.accepted312
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex312 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex312 s).2⟩
    · intro s v l hl hit here
      exact JointListed4111.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed4111.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case4111.input391) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case4111.trace391 Case4111.accepted391
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex391 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex391 s).2⟩
    · intro s v l hl hit here
      exact JointListed4111.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed4111.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case4111.input577) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000000 _ groups Case4111.trace577 Case4111.accepted577
      (assign 100000000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex577 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex577 s).2⟩
    · intro s v l hl hit here
      exact JointListed4111.above100000000000_sound (ls100000000000 s) (down 100000000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed4111.clash100000000000_sound (ls100000000000 r) (down 100000000000 r) (unique 100000000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case4111.input703) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case4111.trace703 Case4111.accepted703
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex703 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex703 s).2⟩
    · intro s v l hl hit here
      exact JointListed4111.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed4111.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
  · apply ListEuler.reject (I:=Case4111.input889) ordinary bal all disj closed (by decide) (by decide)
      JointClosedCut.smooth_100000000 _ groups Case4111.trace889 Case4111.accepted889
      (assign 100000000 (by decide)) (fun p hp le=>List.mem_map.mp (listed100000000 p hp le)) _ _
      JointListArithmetic.highHit_false (fun U=>JointListArithmetic.cutUpper_le_upperN _ _ _ (by decide) (by decide) U)
    · intro s
      exact ⟨(widenIndex889 s).1.trans_lt (window s).1,(window s).2.trans_le (widenIndex889 s).2⟩
    · intro s v l hl hit here
      exact JointListed4111.above100000000_sound (ls100000000 s) (down 100000000 s) hl here hit
    · intro s r v l hl hit hv hp
      exact JointListed4111.clash100000000_sound (ls100000000 r) (down 100000000 r) (unique 100000000 s r) hl hv hp hit
#print axioms no_integer_window
end JointSearch.Arm4111
