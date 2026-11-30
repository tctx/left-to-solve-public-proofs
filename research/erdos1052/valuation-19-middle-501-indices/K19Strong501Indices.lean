import K19Combined681Indices
import K19Nine11Ranges
import K19FilteredThirteenFour

/-! Two stronger screens remove 180 further indices. -/
namespace K19Middle501
open K19Middle
set_option maxHeartbeats 0
set_option maxRecDepth 65000
def hit (k : Nat) := Frozen11NineRangeFilter.selected.has k || Frozen13FourRangeFilter.selected.has k
def check (r : Nat × Nat) := KeyTree.key r.1 == r.2 && hit r.2

theorem projection {L : List (Nat × Nat)} (c : L.all check = true) :
    (L.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp hd
  have v := Bool.and_eq_true_iff.mp (List.all_eq_true.mp c p h)
  rw [beq_iff_eq.mp v.1]
  exact v.2
def data0 : List (Nat × Nat) := [(845, 474283848963632), (3334, 474120470545381), (4223, 474194167261900), (8490, 474178196752429), (9379, 474251902441841), (11868, 474088535028333), (14535, 474309644651288), (17024, 474146257347095)]
theorem ok0 : (data0.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data0) (by decide +kernel)
def data1 : List (Nat × Nat) := [(17913, 474219958071883), (23069, 474277696391966), (25646, 334080389206830), (30802, 334121064931495), (38359, 474066418245620), (39336, 334098559408895), (43515, 474124137871568), (44492, 334139237345861)]
theorem ok1 : (data1.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data1) (by decide +kernel)
def data2 : List (Nat × Nat) := [(48671, 474181864525129), (53026, 334116730599214), (53915, 334168665302542), (58094, 474223626167608), (58182, 334157410748601), (63250, 474281364934297), (70895, 474175713276440), (71784, 474249418579823)]
theorem ok2 : (data2.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data2) (by decide +kernel)
def data3 : List (Nat × Nat) := [(76940, 474307160486850), (79517, 334101143664316), (80318, 474217474377173), (84673, 334141821915926), (85474, 474275212394855), (88051, 334078639483560), (92230, 474095869215030), (93207, 334119314995189)]
theorem ok3 : (data3.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data3) (by decide +kernel)
def data4 : List (Nat × Nat) := [(97386, 474153592426760), (98363, 334159995459237), (101741, 334096809590460), (105920, 474121654678709), (106897, 334137487314378), (111076, 474179381029931), (111965, 474253086903425), (114454, 474089719081901)]
theorem ok4 : (data4.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data4) (by decide +kernel)
def data5 : List (Nat × Nat) := [(117121, 474310829257086), (119610, 474147441544827), (120499, 474221142453686), (125655, 474278880917972), (128232, 334081223584900), (133388, 334121899411155), (134189, 474246934730815), (139345, 474304676335422)]
theorem ok5 : (data5.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data5) (by decide +kernel)
def data6 : List (Nat × Nat) := [(141922, 334099393832346), (147078, 334140071870907), (150456, 334076889769454), (151257, 474183048811792), (154635, 474093386170226), (155612, 334117565068048), (156501, 334169499901085), (159791, 474151109079635)]
theorem ok6 : (data6.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data6) (by decide +kernel)
def data7 : List (Nat × Nat) := [(160680, 474224810558571), (165836, 474282549469465), (168325, 474119171498856), (169214, 474192868013453), (174370, 474250603035204), (179526, 474308345086443), (182103, 334101978094221), (182904, 474218658752772)]
theorem ok7 : (data7.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data7) (by decide +kernel)
def data8 : List (Nat × Nat) := [(187259, 334142656447427), (188060, 474276396914657), (190637, 334079473857260), (195793, 334120149470478), (203350, 474065119347193), (204327, 334097644009541), (208506, 474122838814995), (209395, 474196535899635)]
theorem ok8 : (data8.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data8) (by decide +kernel)
def data9 : List (Nat × Nat) := [(209483, 334138321835053), (213662, 474180565310391), (214551, 474254271367968), (217040, 474090903138427), (218906, 334167749711104), (222196, 474148625745516), (223085, 474222326838446), (228241, 474280065446936)]
theorem ok9 : (data9.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data9) (by decide +kernel)
def data10 : List (Nat × Nat) := [(230730, 474116688332008), (235886, 474174414078556), (236775, 474248119179993), (241931, 474305860928812), (244508, 334100228257881), (249664, 334140906398036), (253042, 334077724138785), (257221, 474094570235910)]
theorem ok10 : (data10.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data10) (by decide +kernel)
def data11 : List (Nat × Nat) := [(258198, 334118399538967), (262377, 474152293289485), (263354, 334159079891554), (266732, 334095894195900), (268422, 474283734007592), (270911, 474120355628940), (271800, 474194052327596), (276067, 474178081821997)]
theorem ok11 : (data11.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data11) (by decide +kernel)
def data12 : List (Nat × Nat) := [(276956, 474251787493543), (279445, 474088420119632), (282112, 474309529688995), (284601, 474146142424404), (285490, 474219843131329), (290646, 474277581437417), (293223, 334080308233044), (298379, 334120983947851)]
theorem ok12 : (data12.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data12) (by decide +kernel)
def data13 : List (Nat × Nat) := [(305936, 474066303342280), (306913, 334098478430706), (315447, 334075974429473), (316248, 474181749593808), (319626, 474092087197910), (320603, 334116649616620), (324782, 474149809949164), (325671, 474223511226164)]
theorem ok13 : (data13.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data13) (by decide +kernel)
def data14 : List (Nat × Nat) := [(325759, 334157329756147), (330827, 474281249978859), (333316, 474117872455890), (338472, 474175598346610), (339361, 474249303632128), (344517, 474307045525159), (347094, 334101062685500), (347895, 474217359437220)]
theorem ok14 : (data14.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data14) (by decide +kernel)
def data15 : List (Nat × Nat) := [(352250, 334141740927251), (353051, 474275097440908), (355628, 334078558510199), (359807, 474095754304552), (360784, 334119234011969), (365940, 334159914466157), (369318, 334096728612695), (373497, 474121539761981)]
theorem ok15 : (data15.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data15) (by decide +kernel)
def data16 : List (Nat × Nat) := [(374386, 474195236644698), (374474, 334137406326753), (378653, 474179266099212), (379542, 474252971954841), (382031, 474089604172914), (384698, 474310714294506), (387187, 474147326621849), (388076, 474221027512844)]
theorem ok16 : (data16.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data16) (by decide +kernel)
def data17 : List (Nat × Nat) := [(393232, 474278765963136), (395809, 334081142610912), (400965, 334121818427308), (406922, 474304561374334), (409499, 334099312853954), (414655, 334139990882655), (418033, 334076808796517), (418834, 474182933880183)]
theorem ok17 : (data17.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data17) (by decide +kernel)
def data18 : List (Nat × Nat) := [(422212, 474093271260350), (423189, 334117484085252), (427368, 474150994155768), (428257, 474224695616841), (428345, 334158164326379), (433413, 474282434513740), (435902, 474119056582730), (441058, 474176782617622)]
theorem ok18 : (data18.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data18) (by decide +kernel)
def data19 : List (Nat × Nat) := [(441947, 474250488087222), (447103, 474308230124466), (449680, 334101897115203), (450481, 474218543812532), (454836, 334142575458549), (455637, 474276281960423), (458214, 334079392883697), (463370, 334120068487056)]
theorem ok19 : (data19.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data19) (by decide +kernel)
def data20 : List (Nat × Nat) := [(470927, 474065004444168), (471904, 334097563031573), (476083, 474122723897980), (477060, 334138240847226), (481239, 474180450379384), (482128, 474254156419097), (484617, 474090788229153), (486483, 334167668716144)]
theorem ok20 : (data20.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data20) (by decide +kernel)
def data21 : List (Nat × Nat) := [(487284, 474311898902975), (489773, 474148510822251), (490662, 474222211897317), (495818, 474279950491813), (498307, 474116573416484), (503463, 474174299149040), (503551, 334122652908849), (504352, 474248004232613)]
theorem ok21 : (data21.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data21) (by decide +kernel)
def data22 : List (Nat × Nat) := [(509508, 474305745967436), (512085, 334100147279287), (517241, 334140825409583), (520619, 334077643165645)]
theorem ok22 : (data22.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data22) (by decide +kernel)
def extraIndices := (data0.map Prod.fst) ++ (data1.map Prod.fst) ++ (data2.map Prod.fst) ++ (data3.map Prod.fst) ++ (data4.map Prod.fst) ++ (data5.map Prod.fst) ++ (data6.map Prod.fst) ++ (data7.map Prod.fst) ++ (data8.map Prod.fst) ++ (data9.map Prod.fst) ++ (data10.map Prod.fst) ++ (data11.map Prod.fst) ++ (data12.map Prod.fst) ++ (data13.map Prod.fst) ++ (data14.map Prod.fst) ++ (data15.map Prod.fst) ++ (data16.map Prod.fst) ++ (data17.map Prod.fst) ++ (data18.map Prod.fst) ++ (data19.map Prod.fst) ++ (data20.map Prod.fst) ++ (data21.map Prod.fst) ++ (data22.map Prod.fst)
theorem extra_hit {d : Nat} (member : d∈extraIndices) : hit (KeyTree.key d)=true := by
  have c : extraIndices.all (fun v=>hit (KeyTree.key v))=true := by
    simp only [extraIndices,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,ok22,Bool.and_self]
  exact List.all_eq_true.mp c d member
def indexTree : Frozen11RangeFilter.Search := (.node (.node (.node (.node (.node (.node (.node (.node .nil 845 .nil) 3334 .nil) 4223 (.node (.node .nil 8490 .nil) 9379 .nil)) 11868 (.node (.node (.node .nil 14535 .nil) 17024 .nil) 17913 (.node (.node .nil 23069 .nil) 25646 .nil))) 30802 (.node (.node (.node (.node .nil 38359 .nil) 39336 .nil) 43515 (.node (.node .nil 44492 .nil) 48671 .nil)) 53026 (.node (.node (.node .nil 53915 .nil) 58094 .nil) 58182 (.node .nil 63250 .nil)))) 70895 (.node (.node (.node (.node (.node .nil 71784 .nil) 76940 .nil) 79517 (.node (.node .nil 80318 .nil) 84673 .nil)) 85474 (.node (.node (.node .nil 88051 .nil) 92230 .nil) 93207 (.node (.node .nil 97386 .nil) 98363 .nil))) 101741 (.node (.node (.node (.node .nil 105920 .nil) 106897 .nil) 111076 (.node (.node .nil 111965 .nil) 114454 .nil)) 117121 (.node (.node (.node .nil 119610 .nil) 120499 .nil) 125655 (.node .nil 128232 .nil))))) 133388 (.node (.node (.node (.node (.node (.node .nil 134189 .nil) 139345 .nil) 141922 (.node (.node .nil 147078 .nil) 150456 .nil)) 151257 (.node (.node (.node .nil 154635 .nil) 155612 .nil) 156501 (.node (.node .nil 159791 .nil) 160680 .nil))) 165836 (.node (.node (.node (.node .nil 168325 .nil) 169214 .nil) 174370 (.node (.node .nil 179526 .nil) 182103 .nil)) 182904 (.node (.node (.node .nil 187259 .nil) 188060 .nil) 190637 (.node .nil 195793 .nil)))) 203350 (.node (.node (.node (.node (.node .nil 204327 .nil) 208506 .nil) 209395 (.node (.node .nil 209483 .nil) 213662 .nil)) 214551 (.node (.node (.node .nil 217040 .nil) 218906 .nil) 222196 (.node .nil 223085 .nil))) 228241 (.node (.node (.node (.node .nil 230730 .nil) 235886 .nil) 236775 (.node (.node .nil 241931 .nil) 244508 .nil)) 249664 (.node (.node (.node .nil 253042 .nil) 257221 .nil) 258198 (.node .nil 262377 .nil)))))) 263354 (.node (.node (.node (.node (.node (.node (.node .nil 266732 .nil) 268422 .nil) 270911 (.node (.node .nil 271800 .nil) 276067 .nil)) 276956 (.node (.node (.node .nil 279445 .nil) 282112 .nil) 284601 (.node (.node .nil 285490 .nil) 290646 .nil))) 293223 (.node (.node (.node (.node .nil 298379 .nil) 305936 .nil) 306913 (.node (.node .nil 315447 .nil) 316248 .nil)) 319626 (.node (.node (.node .nil 320603 .nil) 324782 .nil) 325671 (.node .nil 325759 .nil)))) 330827 (.node (.node (.node (.node (.node .nil 333316 .nil) 338472 .nil) 339361 (.node (.node .nil 344517 .nil) 347094 .nil)) 347895 (.node (.node (.node .nil 352250 .nil) 353051 .nil) 355628 (.node .nil 359807 .nil))) 360784 (.node (.node (.node (.node .nil 365940 .nil) 369318 .nil) 373497 (.node (.node .nil 374386 .nil) 374474 .nil)) 378653 (.node (.node (.node .nil 379542 .nil) 382031 .nil) 384698 (.node .nil 387187 .nil))))) 388076 (.node (.node (.node (.node (.node (.node .nil 393232 .nil) 395809 .nil) 400965 (.node (.node .nil 406922 .nil) 409499 .nil)) 414655 (.node (.node (.node .nil 418033 .nil) 418834 .nil) 422212 (.node (.node .nil 423189 .nil) 427368 .nil))) 428257 (.node (.node (.node (.node .nil 428345 .nil) 433413 .nil) 435902 (.node (.node .nil 441058 .nil) 441947 .nil)) 447103 (.node (.node (.node .nil 449680 .nil) 450481 .nil) 454836 (.node .nil 455637 .nil)))) 458214 (.node (.node (.node (.node (.node .nil 463370 .nil) 470927 .nil) 471904 (.node (.node .nil 476083 .nil) 477060 .nil)) 481239 (.node (.node (.node .nil 482128 .nil) 484617 .nil) 486483 (.node .nil 487284 .nil))) 489773 (.node (.node (.node (.node .nil 490662 .nil) 495818 .nil) 498307 (.node (.node .nil 503463 .nil) 503551 .nil)) 504352 (.node (.node (.node .nil 509508 .nil) 512085 .nil) 517241 (.node .nil 520619 .nil)))))))
theorem ordered : indexTree.list=extraIndices :=
  beq_iff_eq.mp (by decide +kernel : (indexTree.list == extraIndices)=true)
def retained := K19MiddleCombined.retained.filter (fun d=> !(indexTree.find d))
theorem keep {d : Nat} (base : d∈K19MiddleCombined.retained) (ok : d∉extraIndices) : d∈retained := by
  refine List.mem_filter.mpr ⟨base,?_⟩
  cases h : indexTree.find d with
  | false => rfl
  | true => exact False.elim (ok (ordered ▸ Frozen11RangeFilter.found_in indexTree h))
theorem retained_count : retained.length=501 := by decide +kernel
def bulkIndices := retained.filter (fun d=> !K19MiddleCombined.fine.contains d)
theorem bulk_count : bulkIndices.length=480 := by decide +kernel
#print axioms extra_hit
#print axioms bulk_count
end K19Middle501
