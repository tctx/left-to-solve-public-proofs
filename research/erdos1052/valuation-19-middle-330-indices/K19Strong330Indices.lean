import K19Strong501Indices
import K19Twelve11Ranges
import K19Cut13Ranges65

/-! Two stronger screens remove 171 further indices. -/
namespace K19Middle330
open K19Middle
set_option maxHeartbeats 0
set_option maxRecDepth 65000
def hit (k : Nat) := Frozen11TwelveRangeFilter.selected.has k || Frozen13Ranges65.selected.has k
def check (r : Nat × Nat) := KeyTree.key r.1 == r.2 && hit r.2

theorem projection {L : List (Nat × Nat)} (c : L.all check = true) :
    (L.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp hd
  have v := Bool.and_eq_true_iff.mp (List.all_eq_true.mp c p h)
  rw [beq_iff_eq.mp v.1]
  exact v.2
def data0 : List (Nat × Nat) := [(1209, 490103567060445), (3378, 562843505963901), (3947, 323351284134330), (4587, 490010894029274), (8534, 562912034582216), (9743, 490070554963745), (11912, 562805594294828), (17068, 562874118297234)]
theorem ok0 : (data0.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data0) (by decide +kernel)
def data1 : List (Nat × Nat) := [(17637, 323368870794190), (22224, 562942650642732), (38972, 323314420337840), (44128, 323353785259478), (44768, 490014684268033), (49924, 490074345663982), (51382, 281589463329251), (52093, 562809947601261)]
theorem ok1 : (data1.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data1) (by decide +kernel)
def data2 : List (Nat × Nat) := [(52662, 323332004992725), (56360, 562790992577731), (57249, 562878472133701), (57818, 323371372055371), (58458, 490041335535559), (58707, 323421636513071), (61196, 323310226193034), (62405, 562947005009297)]
theorem ok2 : (data2.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data2) (by decide +kernel)
def data3 : List (Nat × Nat) := [(63614, 490101000176415), (65783, 562840558109398), (66352, 323349590604017), (70939, 562909086368799), (79473, 562871170282401), (92843, 323334505968749), (98639, 490045126009784), (101377, 323312727000598)]
theorem ok3 : (data3.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data3) (by decide +kernel)
def data4 : List (Nat × Nat) := [(103795, 490104791112146), (105964, 562844911686277), (107173, 490012117849520), (111120, 562913440475744), (112329, 490071778932997), (114498, 562806999922518), (115067, 323330311563385), (119654, 562875524096065)]
theorem ok4 : (data4.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data4) (by decide +kernel)
def data5 : List (Nat × Nat) := [(124810, 562944056612725), (126019, 490098433305829), (133344, 562906138170823), (141558, 323315227827506), (146714, 323354592847460), (147354, 490015908097745), (152510, 490075569642701), (154679, 562811353239824)]
theorem ok5 : (data5.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data5) (by decide +kernel)
def data6 : List (Nat × Nat) := [(155248, 323332812526310), (158946, 562792398168953), (159835, 562879877943406), (160404, 323372179687276), (161044, 490042559431834), (163782, 323311033672225), (164991, 562948410990166), (166200, 490102224221705)]
theorem ok6 : (data6.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data6) (by decide +kernel)
def data7 : List (Nat × Nat) := [(168369, 562841963824412), (168938, 323350398181523), (169578, 490009551444449), (173525, 562910492254964), (174734, 490069212215455), (176192, 281586513725730), (182059, 562872576073870), (187215, 562941108231595)]
theorem ok7 : (data7.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data7) (by decide +kernel)
def data8 : List (Nat × Nat) := [(200585, 323374680974052), (201225, 490046349915525), (203963, 323313534486036), (206381, 490106015166903), (208550, 562846317412163), (209119, 323352899299818), (210008, 323403160886136), (214915, 490073002905305)]
theorem ok8 : (data8.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data8) (by decide +kernel)
def data9 : List (Nat × Nat) := [(217084, 562808405553719), (217653, 323331119092741), (223449, 490039992867327), (227396, 562945462586230), (228605, 490099657344707), (230774, 562839015977986), (235930, 562907544049625), (249940, 490017131930514)]
theorem ok9 : (data9.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data9) (by decide +kernel)
def data10 : List (Nat × Nat) := [(250873, 290902679947337), (257265, 562812758881897), (257834, 323333620061912), (262990, 323372987321199), (263630, 490043783331166), (265088, 281571902665299), (266368, 323311841153434), (267577, 562949816974545)]
theorem ok10 : (data10.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data10) (by decide +kernel)
def data11 : List (Nat × Nat) := [(268786, 490103448270051), (270955, 562843369542936), (271524, 323351205761045), (272164, 490010775261342), (276111, 562911898144640), (277320, 490070436181353), (277569, 323440842604076), (279489, 562805457883052)]
theorem ok11 : (data11.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data11) (by decide +kernel)
def data12 : List (Nat × Nat) := [(284645, 562873981868849), (285214, 323368792416642), (285898, 290869515467348), (289801, 562942514197736), (299588, 290885335485647), (306549, 323314341973490), (308967, 490107239224718), (317501, 490074226880671)]
theorem ok12 : (data12.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data12) (by decide +kernel)
def data13 : List (Nat × Nat) := [(319670, 562809811188430), (320239, 323331926624113), (324826, 562878335704260), (325395, 323371293677217), (326035, 490041216760249), (328773, 323310147829700), (329982, 562946868563246), (331191, 490100881386643)]
theorem ok13 : (data13.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data13) (by decide +kernel)
def data14 : List (Nat × Nat) := [(333360, 562840421689147), (333929, 323349512231143), (338516, 562908949931938), (360420, 323334427599530), (365576, 323373794957139), (366216, 490045007233554), (368954, 323312648636659), (371372, 490104672321455)]
theorem ok14 : (data14.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data14) (by decide +kernel)
def data15 : List (Nat × Nat) := [(373541, 562844775264970), (374110, 323352013342585), (374750, 490011999081291), (378697, 562913304037828), (379906, 490071660150308), (382075, 562806863510401), (382644, 323330233195183), (387231, 562875387667339)]
theorem ok15 : (data15.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data15) (by decide +kernel)
def data16 : List (Nat × Nat) := [(387800, 323369600042105), (392387, 562943920167388), (393596, 490098314516679), (393845, 323459241984251), (395765, 562837473850798), (400921, 562906001734677), (409135, 323315149462961), (414291, 323354514473373)]
theorem ok16 : (data16.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data16) (by decide +kernel)
def data17 : List (Nat × Nat) := [(414931, 490015789328598), (420087, 490075450859093), (422256, 562811216826651), (422825, 323332734157502), (426523, 562792261760374), (427412, 562879741513624), (427981, 323372101308927), (428621, 490042440656227)]
theorem ok17 : (data17.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data17) (by decide +kernel)
def data18 : List (Nat × Nat) := [(431359, 323310955308696), (432568, 562948274543773), (435946, 562841827403820), (436515, 323350319808452), (437155, 490009432676842), (441102, 562910355817762), (442311, 490069093433388), (449636, 562872439645858)]
theorem ok18 : (data18.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data18) (by decide +kernel)
def data19 : List (Nat × Nat) := [(454792, 562940971786973), (459423, 290849126354132), (468162, 323374602595096), (468802, 490046231138999), (473958, 490105896375916), (476127, 562846180990516), (476696, 323352820926141), (477336, 490013222904297)]
theorem ok19 : (data19.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data19) (by decide +kernel)
def data20 : List (Nat × Nat) := [(477585, 323403082500277), (482492, 490072884122319), (484661, 562808269141260), (485230, 323331040724343), (489817, 562876793469340), (490386, 323370407669585), (491026, 490039874092342), (494973, 562945326140552)]
theorem ok20 : (data20.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data20) (by decide +kernel)
def data21 : List (Nat × Nat) := [(496182, 490099538555261), (498351, 562838879558108), (517517, 490017013161070)]
theorem ok21 : (data21.map Prod.fst).all (fun d=>hit (KeyTree.key d))=true := projection (L:=data21) (by decide +kernel)
def extraIndices := (data0.map Prod.fst) ++ (data1.map Prod.fst) ++ (data2.map Prod.fst) ++ (data3.map Prod.fst) ++ (data4.map Prod.fst) ++ (data5.map Prod.fst) ++ (data6.map Prod.fst) ++ (data7.map Prod.fst) ++ (data8.map Prod.fst) ++ (data9.map Prod.fst) ++ (data10.map Prod.fst) ++ (data11.map Prod.fst) ++ (data12.map Prod.fst) ++ (data13.map Prod.fst) ++ (data14.map Prod.fst) ++ (data15.map Prod.fst) ++ (data16.map Prod.fst) ++ (data17.map Prod.fst) ++ (data18.map Prod.fst) ++ (data19.map Prod.fst) ++ (data20.map Prod.fst) ++ (data21.map Prod.fst)
theorem extra_hit {d : Nat} (member : d∈extraIndices) : hit (KeyTree.key d)=true := by
  have c : extraIndices.all (fun v=>hit (KeyTree.key v))=true := by
    simp only [extraIndices,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,ok19,ok20,ok21,Bool.and_self]
  exact List.all_eq_true.mp c d member
def indexTree : Frozen11RangeFilter.Search := (.node (.node (.node (.node (.node (.node (.node (.node .nil 1209 .nil) 3378 .nil) 3947 (.node (.node .nil 4587 .nil) 8534 .nil)) 9743 (.node (.node (.node .nil 11912 .nil) 17068 .nil) 17637 (.node .nil 22224 .nil))) 38972 (.node (.node (.node (.node .nil 44128 .nil) 44768 .nil) 49924 (.node (.node .nil 51382 .nil) 52093 .nil)) 52662 (.node (.node (.node .nil 56360 .nil) 57249 .nil) 57818 (.node .nil 58458 .nil)))) 58707 (.node (.node (.node (.node (.node .nil 61196 .nil) 62405 .nil) 63614 (.node (.node .nil 65783 .nil) 66352 .nil)) 70939 (.node (.node (.node .nil 79473 .nil) 92843 .nil) 98639 (.node .nil 101377 .nil))) 103795 (.node (.node (.node (.node .nil 105964 .nil) 107173 .nil) 111120 (.node .nil 112329 .nil)) 114498 (.node (.node (.node .nil 115067 .nil) 119654 .nil) 124810 (.node .nil 126019 .nil))))) 133344 (.node (.node (.node (.node (.node (.node .nil 141558 .nil) 146714 .nil) 147354 (.node (.node .nil 152510 .nil) 154679 .nil)) 155248 (.node (.node (.node .nil 158946 .nil) 159835 .nil) 160404 (.node .nil 161044 .nil))) 163782 (.node (.node (.node (.node .nil 164991 .nil) 166200 .nil) 168369 (.node (.node .nil 168938 .nil) 169578 .nil)) 173525 (.node (.node (.node .nil 174734 .nil) 176192 .nil) 182059 (.node .nil 187215 .nil)))) 200585 (.node (.node (.node (.node (.node .nil 201225 .nil) 203963 .nil) 206381 (.node (.node .nil 208550 .nil) 209119 .nil)) 210008 (.node (.node (.node .nil 214915 .nil) 217084 .nil) 217653 (.node .nil 223449 .nil))) 227396 (.node (.node (.node (.node .nil 228605 .nil) 230774 .nil) 235930 (.node .nil 249940 .nil)) 250873 (.node (.node (.node .nil 257265 .nil) 257834 .nil) 262990 (.node .nil 263630 .nil)))))) 265088 (.node (.node (.node (.node (.node (.node (.node .nil 266368 .nil) 267577 .nil) 268786 (.node (.node .nil 270955 .nil) 271524 .nil)) 272164 (.node (.node (.node .nil 276111 .nil) 277320 .nil) 277569 (.node .nil 279489 .nil))) 284645 (.node (.node (.node (.node .nil 285214 .nil) 285898 .nil) 289801 (.node (.node .nil 299588 .nil) 306549 .nil)) 308967 (.node (.node (.node .nil 317501 .nil) 319670 .nil) 320239 (.node .nil 324826 .nil)))) 325395 (.node (.node (.node (.node (.node .nil 326035 .nil) 328773 .nil) 329982 (.node (.node .nil 331191 .nil) 333360 .nil)) 333929 (.node (.node (.node .nil 338516 .nil) 360420 .nil) 365576 (.node .nil 366216 .nil))) 368954 (.node (.node (.node (.node .nil 371372 .nil) 373541 .nil) 374110 (.node .nil 374750 .nil)) 378697 (.node (.node (.node .nil 379906 .nil) 382075 .nil) 382644 (.node .nil 387231 .nil))))) 387800 (.node (.node (.node (.node (.node (.node .nil 392387 .nil) 393596 .nil) 393845 (.node (.node .nil 395765 .nil) 400921 .nil)) 409135 (.node (.node (.node .nil 414291 .nil) 414931 .nil) 420087 (.node .nil 422256 .nil))) 422825 (.node (.node (.node (.node .nil 426523 .nil) 427412 .nil) 427981 (.node (.node .nil 428621 .nil) 431359 .nil)) 432568 (.node (.node (.node .nil 435946 .nil) 436515 .nil) 437155 (.node .nil 441102 .nil)))) 442311 (.node (.node (.node (.node (.node .nil 449636 .nil) 454792 .nil) 459423 (.node (.node .nil 468162 .nil) 468802 .nil)) 473958 (.node (.node (.node .nil 476127 .nil) 476696 .nil) 477336 (.node .nil 477585 .nil))) 482492 (.node (.node (.node (.node .nil 484661 .nil) 485230 .nil) 489817 (.node .nil 490386 .nil)) 491026 (.node (.node (.node .nil 494973 .nil) 496182 .nil) 498351 (.node .nil 517517 .nil)))))))
theorem ordered : indexTree.list=extraIndices :=
  beq_iff_eq.mp (by decide +kernel : (indexTree.list == extraIndices)=true)
def retained := K19Middle501.retained.filter (fun d=> !(indexTree.find d))
theorem keep {d : Nat} (base : d∈K19Middle501.retained) (ok : d∉extraIndices) : d∈retained := by
  refine List.mem_filter.mpr ⟨base,?_⟩
  cases h : indexTree.find d with
  | false => rfl
  | true => exact False.elim (ok (ordered ▸ Frozen11RangeFilter.found_in indexTree h))
theorem retained_count : retained.length=330 := by decide +kernel
def bulkIndices := retained.filter (fun d=> !K19MiddleCombined.fine.contains d)
theorem bulk_count : bulkIndices.length=309 := by decide +kernel
#print axioms extra_hit
#print axioms bulk_count
end K19Middle330
