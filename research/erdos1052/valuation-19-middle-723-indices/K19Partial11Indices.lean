import K19Middle8Partition
import K19FastIndicesBlock00
import K19FastIndicesBlock01
import K19FastIndicesBlock02
import K19FastIndicesBlock03
import K19FastIndicesBlock04
import K19FastIndicesBlock05
import K19FastIndicesBlock06
import K19FastIndicesBlock07
import K19FastIndicesBlock08
import K19FastIndicesBlock09
import K19FastIndicesBlock10
import K19FastIndicesBlock11

/-! A linear-order audit and binary membership lookup for screened candidates. -/
namespace Frozen11RangeFilter
open K19Middle Frozen11RangeFast
set_option maxHeartbeats 0
set_option maxRecDepth 65000
def excludedIndices : List Nat := (group0.map Prod.fst) ++ (group1.map Prod.fst) ++ (group2.map Prod.fst) ++ (group3.map Prod.fst) ++ (group4.map Prod.fst) ++ (group5.map Prod.fst) ++ (group6.map Prod.fst) ++ (group7.map Prod.fst) ++ (group8.map Prod.fst) ++ (group9.map Prod.fst) ++ (group10.map Prod.fst) ++ (group11.map Prod.fst)
theorem indices_hit {d : Nat} (member : d∈excludedIndices) : selected.has (KeyTree.key d)=true := by
  have audit : excludedIndices.all (fun v=>selected.has (KeyTree.key v))=true := by
    simp only [excludedIndices,List.all_append,group0_ok,group1_ok,group2_ok,group3_ok,group4_ok,group5_ok,group6_ok,group7_ok,group8_ok,group9_ok,group10_ok,group11_ok,Bool.and_self]
  exact List.all_eq_true.mp audit d member

def increasing (start : Nat) : List Nat → Bool
  | [] => true
  | a::xs => decide (start<a) && increasing a xs

theorem mem_gt {xs : List Nat} {start : Nat} (h : increasing start xs=true) {p : Nat} (m : p∈xs) :
    start<p := by
  induction xs generalizing start with
  | nil => simp at m
  | cons a xs ih =>
    obtain ⟨lt,rest⟩ := Bool.and_eq_true_iff.mp h
    have small : start<a := of_decide_eq_true lt
    rcases List.mem_cons.mp m with rfl|m
    · exact small
    · exact Nat.lt_trans small (ih rest m)

theorem nodup_of_increasing {xs : List Nat} {start : Nat} (h : increasing start xs=true) : xs.Nodup := by
  induction xs generalizing start with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨_,rest⟩ := Bool.and_eq_true_iff.mp h
    exact List.nodup_cons.mpr ⟨fun bad=>Nat.lt_irrefl a (mem_gt rest bad),ih rest⟩

theorem distinct_count : excludedIndices.Nodup ∧ excludedIndices.length=372 :=
  ⟨nodup_of_increasing (start:=0) (by decide +kernel),by decide +kernel⟩

inductive Search where
  | nil
  | node (l : Search) (v : Nat) (r : Search)

def Search.list : Search → List Nat
  | .nil => []
  | .node l v r => l.list ++ v::r.list

def Search.find (d : Nat) : Search → Bool
  | .nil => false
  | .node l v r => if d<v then l.find d else if d=v then true else r.find d

theorem found_in {d : Nat} (t : Search) (h : t.find d=true) : d∈t.list := by
  induction t with
  | nil => contradiction
  | node l v r il ir =>
    change d∈l.list ++ v::r.list
    by_cases lt : d<v
    · exact List.mem_append_left _ (il (by simpa [Search.find,lt] using h))
    · by_cases eq : d=v
      · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl eq))
      · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inr (ir (by simpa [Search.find,lt,eq] using h))))

def indexTree : Search := (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 1600 .nil) 2125 .nil) 2489 (.node (.node .nil 2667 .nil) 5200 .nil)) 6045 (.node (.node (.node .nil 6934 .nil) 7281 .nil) 10312 (.node (.node .nil 10356 .nil) 10659 .nil))) 11023 (.node (.node (.node (.node .nil 11201 .nil) 15468 .nil) 15815 (.node (.node .nil 16179 .nil) 16357 .nil)) 16704 (.node (.node (.node .nil 20624 .nil) 21860 .nil) 24349 (.node (.node .nil 29505 .nil) 30394 .nil)))) 31647 (.node (.node (.node (.node (.node .nil 31691 .nil) 35550 .nil) 36803 (.node (.node .nil 36847 .nil) 37514 .nil)) 38928 (.node (.node (.node .nil 40181 .nil) 41781 .nil) 42670 (.node (.node .nil 42848 .nil) 45337 .nil))) 45381 (.node (.node (.node (.node .nil 46048 .nil) 46226 .nil) 50493 (.node (.node .nil 50537 .nil) 50840 .nil)) 51204 (.node (.node (.node .nil 55649 .nil) 59027 .nil) 59738 (.node .nil 59916 .nil))))) 60627 (.node (.node (.node (.node (.node (.node .nil 60805 .nil) 64227 .nil) 64530 (.node (.node .nil 64894 .nil) 65072 .nil)) 65419 (.node (.node (.node .nil 69339 .nil) 70575 .nil) 73064 (.node (.node .nil 75731 .nil) 78220 .nil))) 79109 (.node (.node (.node (.node .nil 80362 .nil) 84265 .nil) 85518 (.node (.node .nil 86229 .nil) 91385 .nil)) 91563 (.node (.node (.node .nil 92799 .nil) 94052 .nil) 94096 (.node (.node .nil 97955 .nil) 99208 .nil)))) 99252 (.node (.node (.node (.node (.node .nil 99919 .nil) 100097 .nil) 100808 (.node (.node .nil 102586 .nil) 104186 .nil)) 105075 (.node (.node (.node .nil 105253 .nil) 107742 .nil) 108631 (.node (.node .nil 109342 .nil) 109520 .nil))) 109867 (.node (.node (.node (.node .nil 112898 .nil) 112942 .nil) 113245 (.node (.node .nil 113609 .nil) 113787 .nil)) 118054 (.node (.node (.node .nil 118401 .nil) 118765 .nil) 119290 (.node .nil 123210 .nil)))))) 124446 (.node (.node (.node (.node (.node (.node (.node .nil 126935 .nil) 132091 .nil) 132980 (.node (.node .nil 134233 .nil) 138136 .nil)) 139389 (.node (.node (.node .nil 141514 .nil) 142767 .nil) 144367 (.node (.node .nil 146670 .nil) 147923 .nil))) 147967 (.node (.node (.node (.node .nil 148634 .nil) 148812 .nil) 149523 (.node (.node .nil 153079 .nil) 153123 .nil)) 153790 (.node (.node (.node .nil 153968 .nil) 156457 .nil) 158057 (.node (.node .nil 158235 .nil) 161613 .nil)))) 161960 (.node (.node (.node (.node (.node .nil 162324 .nil) 162502 .nil) 163213 (.node (.node .nil 163391 .nil) 166769 .nil)) 167116 (.node (.node (.node .nil 167480 .nil) 167658 .nil) 168005 (.node (.node .nil 170191 .nil) 171036 .nil))) 172272 (.node (.node (.node (.node .nil 173161 .nil) 175650 .nil) 181348 (.node (.node .nil 181695 .nil) 188104 .nil)) 189340 (.node (.node (.node .nil 195385 .nil) 196638 .nil) 196682 (.node .nil 200541 .nil))))) 201794 (.node (.node (.node (.node (.node (.node .nil 201838 .nil) 202505 .nil) 202683 (.node (.node .nil 205172 .nil) 206772 .nil)) 206950 (.node (.node (.node .nil 207661 .nil) 207839 .nil) 210328 (.node (.node .nil 210372 .nil) 211217 .nil))) 211928 (.node (.node (.node (.node .nil 215484 .nil) 216373 .nil) 220640 (.node (.node .nil 220987 .nil) 221351 .nil)) 221529 (.node (.node (.node .nil 224062 .nil) 224729 .nil) 224907 (.node .nil 225796 .nil)))) 227032 (.node (.node (.node (.node (.node .nil 229521 .nil) 230063 .nil) 230410 (.node (.node .nil 234677 .nil) 238055 .nil)) 240722 (.node (.node (.node .nil 243211 .nil) 244100 .nil) 245353 (.node (.node .nil 246953 .nil) 249256 .nil))) 250509 (.node (.node (.node (.node .nil 250553 .nil) 251220 .nil) 251398 (.node (.node .nil 252109 .nil) 255665 .nil)) 255709 (.node (.node (.node .nil 256376 .nil) 256554 .nil) 259043 (.node .nil 259087 .nil))))))) 260643 (.node (.node (.node (.node (.node (.node (.node (.node .nil 260821 .nil) 264199 .nil) 264243 (.node (.node .nil 264546 .nil) 265977 .nil)) 269355 (.node (.node (.node .nil 269702 .nil) 270066 .nil) 272777 (.node (.node .nil 274511 .nil) 274858 .nil))) 277889 (.node (.node (.node (.node .nil 277933 .nil) 278600 .nil) 278778 (.node (.node .nil 283045 .nil) 283392 .nil)) 283756 (.node (.node (.node .nil 283934 .nil) 284281 .nil) 289437 (.node (.node .nil 291926 .nil) 297082 .nil)))) 297971 (.node (.node (.node (.node (.node .nil 299224 .nil) 303127 .nil) 304380 (.node (.node .nil 304424 .nil) 306505 .nil)) 307758 (.node (.node (.node .nil 309358 .nil) 310247 .nil) 310425 (.node (.node .nil 312914 .nil) 312958 .nil))) 313625 (.node (.node (.node (.node .nil 314514 .nil) 318070 .nil) 318114 (.node (.node .nil 318417 .nil) 318781 .nil)) 318959 (.node (.node (.node .nil 323226 .nil) 326648 .nil) 327315 (.node .nil 327493 .nil))))) 328204 (.node (.node (.node (.node (.node (.node .nil 331804 .nil) 332107 .nil) 332471 (.node (.node .nil 332649 .nil) 332996 .nil)) 336916 (.node (.node (.node .nil 338152 .nil) 340641 .nil) 343308 (.node (.node .nil 345797 .nil) 346686 .nil))) 347939 (.node (.node (.node (.node .nil 351842 .nil) 353095 .nil) 353806 (.node (.node .nil 358295 .nil) 358962 .nil)) 359140 (.node (.node (.node .nil 361629 .nil) 363229 .nil) 365532 (.node .nil 366785 .nil)))) 366829 (.node (.node (.node (.node (.node .nil 367496 .nil) 367674 .nil) 368385 (.node (.node .nil 370163 .nil) 371763 .nil)) 372288 (.node (.node (.node .nil 372652 .nil) 372830 .nil) 375319 (.node (.node .nil 375363 .nil) 376208 .nil))) 376919 (.node (.node (.node (.node .nil 377097 .nil) 377444 .nil) 380475 (.node (.node .nil 380519 .nil) 380822 .nil)) 381186 (.node (.node (.node .nil 381364 .nil) 385631 .nil) 385978 (.node .nil 386342 .nil)))))) 386867 (.node (.node (.node (.node (.node (.node (.node .nil 390787 .nil) 394512 .nil) 399668 (.node (.node .nil 400557 .nil) 401810 .nil)) 406966 (.node (.node (.node .nil 410344 .nil) 411944 .nil) 412833 (.node (.node .nil 414247 .nil) 415500 .nil))) 415544 (.node (.node (.node (.node .nil 416211 .nil) 416389 .nil) 417100 (.node (.node .nil 420656 .nil) 420700 .nil)) 421367 (.node (.node (.node .nil 421545 .nil) 424034 .nil) 425812 (.node (.node .nil 429190 .nil) 429234 .nil)))) 429537 (.node (.node (.node (.node (.node .nil 429901 .nil) 430790 .nil) 430968 (.node (.node .nil 434346 .nil) 434390 .nil)) 434693 (.node (.node (.node .nil 435057 .nil) 435235 .nil) 437768 (.node (.node .nil 438613 .nil) 439502 .nil))) 439849 (.node (.node (.node (.node .nil 440738 .nil) 442924 .nil) 443227 (.node (.node .nil 443769 .nil) 445894 .nil)) 448383 (.node (.node (.node .nil 448925 .nil) 449272 .nil) 455681 (.node .nil 456917 .nil))))) 462962 (.node (.node (.node (.node (.node (.node .nil 464215 .nil) 464259 .nil) 468118 (.node (.node .nil 469371 .nil) 469415 .nil)) 470082 (.node (.node (.node .nil 470260 .nil) 470971 .nil) 475238 (.node (.node .nil 475416 .nil) 477905 .nil))) 477949 (.node (.node (.node (.node .nil 478794 .nil) 479505 .nil) 479683 (.node (.node .nil 483061 .nil) 483105 .nil)) 483408 (.node (.node (.node .nil 483772 .nil) 483950 .nil) 488217 (.node .nil 488564 .nil)))) 489106 (.node (.node (.node (.node (.node .nil 489453 .nil) 491639 .nil) 492306 (.node (.node .nil 493373 .nil) 494609 .nil)) 497098 (.node (.node (.node .nil 497640 .nil) 497987 .nil) 502254 (.node (.node .nil 503143 .nil) 508299 .nil))) 509552 (.node (.node (.node (.node .nil 511677 .nil) 512930 .nil) 514530 (.node (.node .nil 518797 .nil) 518975 .nil)) 519686 (.node (.node (.node .nil 523242 .nil) 523286 .nil) 523953 (.node .nil 524131 .nil))))))))
theorem ordered : indexTree.list = excludedIndices :=
  beq_iff_eq.mp (by decide +kernel : (indexTree.list == excludedIndices)=true)
def keptIndices := Cut8.remaining.filter (fun d=> !(indexTree.find d))
theorem is_kept {d : Nat} (base : d∈Cut8.remaining) (notBad : d∉excludedIndices) : d∈keptIndices := by
  refine List.mem_filter.mpr ⟨base,?_⟩
  cases h : indexTree.find d with
  | false => rfl
  | true => exact False.elim (notBad (ordered ▸ found_in indexTree h))
theorem survivors_count : keptIndices.length=723 := by decide +kernel
#print axioms indices_hit
#print axioms survivors_count
end Frozen11RangeFilter
